/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdarg.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/parser_internal.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static void diagnostic(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_INFO) {
        fprintf(stderr, "%d ", level);
        vfprintf(stderr, fmt, args);
    }
}

/* Input is length-prefixed fragments. Empty records flush, UINT32_MAX resets
 * the parser, and bit 31 toggles complete-frame mode before processing. */
int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    av_log_set_callback(diagnostic);
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    int direct = atoi(argv[2]);
    FILE *input = fopen(argv[3], "rb"), *packets = fopen(argv[4], "wb");
    if (!codec || !input || !packets) return 3;
    AVCodecParserContext *p = av_parser_init(codec->id);
    AVCodecContext *c = avcodec_alloc_context3(codec);
    uint8_t *buffer = NULL;
    unsigned capacity = 0;
    int64_t pos = 0;
    int record = 0;
    uint8_t tag[4];
    while (fread(tag, 1, 4, input) == 4) {
        unsigned len = AV_RB32(tag);
        if (len == UINT32_MAX) {
            av_parser_close(p);
            p = av_parser_init(codec->id);
            pos = 0;
            puts("reset");
            continue;
        }
        p->flags = len >> 31 ? PARSER_FLAG_COMPLETE_FRAMES : 0;
        len &= 0x7fffffff;
        av_fast_padded_mallocz(&buffer, &capacity, len);
        if (!p || !buffer || fread(buffer, 1, len, input) != len) return 4;
        int offset = 0, pending = 0;
        do {
            int out_size;
            const uint8_t *out = NULL;
            int amount = (int)len - offset;
            int64_t ts = record % 3 ? AV_NOPTS_VALUE : 32000 + pos;
            int used;
            if (direct) {
                const FFCodecParser *impl = (const FFCodecParser *)p->parser;
                used = impl->parse(p, c, &out, &out_size, buffer + offset, amount);
            } else {
                uint8_t *packet;
                used = av_parser_parse2(p, c, &packet, &out_size, buffer + offset, amount, ts, ts, pos);
                out = packet;
            }
            fprintf(stdout, "%"PRId64" %d %d %d %d %d %"PRId64" %"PRId64" %"PRId64
                    " %d %d %d %d %d %"PRIu64" %"PRId64"\n",
                    pos, amount, used, out_size, p->key_frame, p->duration, p->pts, p->frame_offset,
                    p->next_frame_offset, c->sample_fmt, c->sample_rate, c->frame_size,
                    c->bits_per_raw_sample, c->ch_layout.nb_channels, c->ch_layout.u.mask, c->bit_rate);
            if (out_size && fwrite(out, 1, out_size, packets) != out_size) return 5;
            if (!amount) break;
            if (used > amount) return 6;
            if (used > 0) { offset += used; pos += used; pending = 0; }
            else if (++pending > 16) return 7;
        } while ((unsigned)offset < len);
        record++;
    }
    av_parser_close(p);
    avcodec_free_context(&c);
    av_free(buffer);
    return ferror(input) || fclose(input) || fclose(packets);
}
