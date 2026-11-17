/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

int main(void)
{
    AVCodecContext *c = NULL;
    AVCodecParserContext *p = NULL;
    uint8_t hdr[9];
    unsigned i = 0;
    while (fread(hdr, 1, sizeof(hdr), stdin) == sizeof(hdr)) {
        unsigned flags = hdr[0], n = AV_RB32(hdr + 1), extra = AV_RB32(hdr + 5);
        uint8_t *input = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE), *out = NULL;
        int wrote, ret;
        if (flags & 1) {
            av_parser_close(p);
            avcodec_free_context(&c);
            p = av_parser_init(AV_CODEC_ID_EVC);
            c = avcodec_alloc_context3(NULL);
            if (!c || !p)
                return 2;
            c->codec_id = AV_CODEC_ID_EVC;
            c->codec_type = AVMEDIA_TYPE_VIDEO;
            c->framerate = (AVRational){37, 19};
        }
        if (flags & 2) {
            av_freep(&c->extradata);
            c->extradata_size = extra;
            c->extradata = av_mallocz(extra + AV_INPUT_BUFFER_PADDING_SIZE);
            if (!c->extradata || fread(c->extradata, 1, extra, stdin) != extra)
                return 2;
        }
        if (!input || fread(input, 1, n, stdin) != n)
            return 2;
        ret = av_parser_parse2(p, c, &out, &wrote, input, n, i, i, i * 16);
        printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d/%d\n",
               ret, wrote, wrote > 0 && out == input, p->key_frame, p->pict_type, p->picture_structure,
               p->coded_width, p->coded_height, p->width, p->height, p->format, c->profile,
               p->output_picture_number, c->pix_fmt, c->framerate.num, c->framerate.den);
        if (wrote > 0)
            fwrite(out, 1, wrote, stdout);
        av_free(input);
        i++;
    }
    av_parser_close(p);
    avcodec_free_context(&c);
    return ferror(stdin) || ferror(stdout);
}
