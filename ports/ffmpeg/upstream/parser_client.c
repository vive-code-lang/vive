/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_desc.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static void diagnostic(void *ctx, int level, const char *fmt, va_list args)
{
    printf("log %d ", level);
    vprintf(fmt, args);
}

int main(int argc, char **argv)
{
    const AVCodecDescriptor *desc = argc == 2 ? avcodec_descriptor_get_by_name(argv[1]) : NULL;
    AVCodecParserContext *s = desc ? av_parser_init(desc->id) : NULL;
    AVCodecContext *c = avcodec_alloc_context3(NULL);
    uint8_t record[8];
    if (!s || !c) return 1;
    c->codec_id = desc->id;
    c->codec_type = desc->type;
    c->color_primaries = AVCOL_PRI_BT709;
    c->color_trc = AVCOL_TRC_BT709;
    av_log_set_callback(diagnostic);

    while (fread(record, 1, sizeof(record), stdin) == sizeof(record)) {
        int n = AV_RB32(record + 4), out_size = 0;
        uint8_t *packet = av_mallocz((size_t)n + AV_INPUT_BUFFER_PADDING_SIZE), *out = NULL;
        if (!packet || fread(packet, 1, n, stdin) != (size_t)n) return 1;
        c->codec_tag = AV_RB32(record);
        int used = av_parser_parse2(s, c, &out, &out_size, packet, n, 0, 0, 0);
        printf("parse %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
               n, used, out_size, out == packet, c->profile, c->color_primaries, c->color_trc,
               s->width, s->height, s->coded_width, s->coded_height, s->format,
               s->key_frame, s->pict_type, s->field_order, s->picture_structure);
        av_free(packet);
    }
    av_parser_close(s);
    avcodec_free_context(&c);
    return ferror(stdin) != 0;
}
