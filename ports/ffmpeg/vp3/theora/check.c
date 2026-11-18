/* Compare partial or accepted header state in the registered decoder translation unit. */
#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/vp3.c"

static unsigned number(void)
{
    uint8_t bytes[4];
    if (fread(bytes, 1, 4, stdin) != 4) exit(2);
    return AV_RL32(bytes);
}

int main(void)
{
    const unsigned count = number();
    av_log_set_level(AV_LOG_ERROR);
    for (unsigned test = 0; test < count; test++) {
        AVCodecContext *c = avcodec_alloc_context3(NULL);
        Vp3DecodeContext *s = av_mallocz(sizeof(*s));
        if (!c || !s) return 3;
        c->priv_data = s; s->avctx = c; s->theora = 1;
        if (number()) c->flags2 |= AV_CODEC_FLAG2_IGNORE_CROP;
        const unsigned parts = number();
        for (unsigned j = 0; j < parts; j++) {
            const unsigned setup = number(), n = number();
            uint8_t *p = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
            GetBitContext bits;
            if (!p || fread(p, 1, n, stdin) != n || init_get_bits8(&bits, p, n) < 0) return 4;
            skip_bits_long(&bits, 56);
            int rc = setup ? theora_decode_tables(c, &bits) : theora_decode_header(c, &bits);
            const int32_t fields[] = {
                rc, get_bits_count(&bits), s->theora_header, s->theora_tables, s->theora, s->flipped_image,
                s->width, s->height, s->offset_x, s->offset_y, c->coded_width, c->coded_height, c->width, c->height,
                c->framerate.num, c->framerate.den, c->sample_aspect_ratio.num, c->sample_aspect_ratio.den,
                c->pix_fmt, c->color_primaries, c->color_trc, c->colorspace
            };
            fwrite(fields, 1, sizeof(fields), stdout);
#define WRITE(field) fwrite(s->field, 1, sizeof(s->field), stdout)
            WRITE(filter_limit_values); WRITE(coded_ac_scale_factor); WRITE(coded_dc_scale_factor);
            WRITE(base_matrix); WRITE(qr_count); WRITE(qr_size); WRITE(qr_base); WRITE(huffman_table);
#undef WRITE
            av_free(p);
        }
        c->priv_data = NULL;
        av_free(s); avcodec_free_context(&c);
    }
    return ferror(stdin) || ferror(stdout);
}
