/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observe the decoder's private DRC metadata, which is not part of AVFrame. */
#include <stdio.h>
#include "libavutil/internal.h"
#include "libavcodec/aac/aacdec.c"

static void field(int value)
{
    uint8_t out[4];
    AV_WL32(out, value);
    fwrite(out, sizeof(out), 1, stdout);
}

static void put(uint8_t *buffer, int pos, int width, unsigned value)
{
    for (int j = 0; j < width; j++) {
        int at = pos + j, bit = 7 - (at % 8);
        buffer[at / 8] = (buffer[at / 8] & ~(1u << bit)) | ((value >> (width - j - 1) & 1) << bit);
    }
}

int main(void)
{
    static const char *const tags[] = {
        "libfaac 1.24", "libfaac-1.+5", "libfaac 1.  +2", "libfaac 1.", "libfaac.1",
        "libfaac\t07.00abc", " libfaac 1.1", "LibFaac 1.0", "libfaac  4.0", "libfaac 4x.2"
    };
    const AVCodec *codec = avcodec_find_decoder_by_name("aac");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    if (avcodec_open2(ctx, codec, NULL) < 0) return 2;
    AACDecContext *ac = ctx->priv_data;
    unsigned random = 31;
    for (int i = 0; i < 4096; i++) {
        uint8_t buffer[280 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
        int size = i % 23 ? 8 + i % 257 : 1, start = i % 8;
        GetBitContext gb;
        for (int j = 0; j < size; j++) {
            random = random * 1664525 + 1013904223;
            buffer[j] = random >> 16;
        }
        int kind = i % 4 ? EXT_DYNAMIC_RANGE : i % 12 ? EXT_FILL : EXT_SBR_DATA;
        put(buffer, start, 4, kind);
        if (kind == EXT_FILL) {
            const char *tag = tags[(i / 4) % FF_ARRAY_ELEMS(tags)];
            for (int k = 0; tag[k]; k++) put(buffer, start + 17 + 8 * k, 8, tag[k]);
        }
        memset(&ac->che_drc, 0x35, sizeof(ac->che_drc));
        ctx->internal->skip_samples = 0;
        if (init_get_bits(&gb, buffer, size * 8) < 0) return 2;
        skip_bits_long(&gb, start);
        int ret = decode_extension_payload(ac, &gb, size, NULL, TYPE_END);
        field(ret); field(get_bits_count(&gb)); field(ctx->internal->skip_samples);
        field(ac->che_drc.pce_instance_tag); field(ac->che_drc.band_incr);
        field(ac->che_drc.interpolation_scheme); field(ac->che_drc.prog_ref_level);
        for (int j = 0; j < MAX_CHANNELS; j++) field(ac->che_drc.exclude_mask[j]);
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(ac->che_drc.band_top); j++) {
            field(ac->che_drc.band_top[j]); field(ac->che_drc.dyn_rng_sgn[j]); field(ac->che_drc.dyn_rng_ctl[j]);
        }
    }
    avcodec_free_context(&ctx);
    return ferror(stdout);
}
