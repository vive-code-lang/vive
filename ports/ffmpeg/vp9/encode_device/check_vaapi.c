/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Follow the registered VP9 VAAPI encoder's callbacks through complete GOPs.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <va/va.h>
#include <va/va_enc_vp9.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavcodec/vaapi_encode.h"
#include "libavutil/opt.h"

extern const FFCodec ff_vp9_vaapi_encoder, original_vp9_vaapi_encoder;
extern __typeof__(ff_vaapi_encode_init) __wrap_ff_vaapi_encode_init;
static int open_status;
int __wrap_ff_vaapi_encode_init(AVCodecContext *ctx) { return open_status; }

typedef struct Receipt {
    VAEncSequenceParameterBufferVP9 sequence;
    VAEncPictureParameterBufferVP9 template, pics[8];
    int slot[8], width, height, roi, packed;
} Receipt;

static uint32_t random_word(uint32_t *v) { *v ^= *v << 13; *v ^= *v >> 17; *v ^= *v << 5; return *v; }
static void seeded(void *data, size_t n, uint32_t *rng)
{
    uint8_t *out = data;
    for (size_t i = 0; i < n; ++i) out[i] = random_word(rng);
}

static AVCodecContext *encoder(const FFCodec *codec)
{
    AVCodecContext *ctx = avcodec_alloc_context3(&codec->p);
    if (!ctx) abort();
    for (int i = -1; i <= 1; ++i) {
        open_status = i;
        if (codec->init(ctx) != i) abort();
    }
    return ctx;
}

static unsigned run(AVCodecContext *ctx, unsigned k, Receipt *r)
{
    VAAPIEncodeContext *va = ctx->priv_data;
    FFHWBaseEncodeContext *base = &va->base;
    const VAAPIEncodeType *type = va->codec;
    VAAPIEncodeRCMode rate = { .quality = (k & 3) != 0 };
    uint32_t seed = k + 0x566f66a3;
    static const int widths[] = {1, 63, 64, 65, 4095, 4096, 4097, 8192, 8193, 12289, 16384, 32767};
    static const float factors[] = { -1.f, 0.f, .01f, .499f, .5f, .99999f, 1.f, 1.15f, 1.45f, 2.f };
    memset(r, 0, sizeof(*r)); seeded(&r->sequence, sizeof(r->sequence), &seed);
    seeded(&r->template, sizeof(r->template), &seed);
    ctx->width = widths[k % (sizeof(widths) / sizeof(*widths))];
    ctx->height = 1 + random_word(&seed) % 4352;
    ctx->i_quant_factor = factors[(k / 2) % 10]; ctx->b_quant_factor = factors[(k / 13) % 10];
    ctx->i_quant_offset = ((int)(random_word(&seed) & 1023) - 512) / 8.f;
    ctx->b_quant_offset = ((int)(random_word(&seed) & 1023) - 512) / 8.f;
    base->gop_size = k % 501; base->max_b_depth = k % 6;
    va->rc_mode = &rate; va->va_rc_mode = (k & 2) ? VA_RC_CQP : VA_RC_CBR;
    va->rc_quality = (int)(random_word(&seed) % 511) - 63; va->va_bit_rate = random_word(&seed);
    va->codec_sequence_params = &r->sequence; va->codec_picture_params = &r->template;
    if (av_opt_set_int(va, "loop_filter_level", k % 64, 0) ||
        av_opt_set_int(va, "loop_filter_sharpness", k % 16, 0)) abort();
    if (type->get_encoder_caps(ctx) || type->configure(ctx) || type->init_sequence_params(ctx)) abort();
    r->width = base->surface_width; r->height = base->surface_height; r->roi = va->roi_quant_range;
    r->packed = va->desired_packed_headers;

    FFHWBaseEncodePicture pic[8] = { 0 };
    VAAPIEncodePicture hw[8] = { 0 };
    unsigned count = 3 + base->max_b_depth;
    for (unsigned i = 0; i < count; ++i) {
        r->pics[i] = r->template;
        hw[i].codec_picture_params = &r->pics[i];
        hw[i].recon_surface = 16 + 7 * i; hw[i].output_buffer = 100 + 3 * i;
        pic[i].priv = &hw[i]; pic[i].codec_priv = &r->slot[i];
        pic[i].display_order = (int64_t)i - (int)(k % 7); pic[i].encode_order = k % 4 - (int64_t)i;
        if (!i) pic[i].type = FF_HW_PICTURE_TYPE_IDR;
        else if (i < 3) {
            pic[i].type = FF_HW_PICTURE_TYPE_P;
            pic[i].refs[0][0] = &pic[i - 1]; pic[i].nb_refs[0] = 1;
        } else {
            pic[i].type = FF_HW_PICTURE_TYPE_B; pic[i].b_depth = i - 2;
            pic[i].refs[0][0] = &pic[i - 1]; pic[i].nb_refs[0] = 1;
            pic[i].refs[1][0] = &pic[1]; pic[i].nb_refs[1] = 1;
            if (i >= 4 && (k & 1)) {
                pic[i].refs[0][1] = &pic[2]; pic[i].nb_refs[0] = 2;
            }
        }
        if (type->init_picture_params(ctx, &pic[i])) abort();
    }
    return count;
}

int main(void)
{
    AVCodecContext *a = encoder(&original_vp9_vaapi_encoder), *b = encoder(&ff_vp9_vaapi_encoder);
    size_t pictures = 0;
    for (unsigned k = 0; k < 8192; ++k) {
        Receipt stock, vive;
        pictures += run(a, k, &stock); run(b, k, &vive);
        if (memcmp(&stock, &vive, sizeof(stock))) {
            for (size_t i = 0; i < sizeof(stock); i++)
                if (((uint8_t *)&stock)[i] != ((uint8_t *)&vive)[i]) {
                    fprintf(stderr, "VAAPI GOP %u differs at byte %zu (%02x vs %02x)\n",
                            k, i, ((uint8_t *)&stock)[i], ((uint8_t *)&vive)[i]); break;
                }
            return 1;
        }
    }
    avcodec_free_context(&a); avcodec_free_context(&b);
    printf("8,192 registered VAAPI encoder GOPs and %zu SDK picture buffers matched, including references, tile boundaries, rates, quantizers, reordered frames, and open failures.\n", pictures);
    return 0;
}
