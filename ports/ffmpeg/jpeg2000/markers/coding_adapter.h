/* SPDX-License-Identifier: LGPL-2.1-or-later
 * JPEG 2000 decoder marker ABI, after FFmpeg 8.1.1 jpeg2000dec.c.
 * Copyright (c) 2007 Kamil Nowosad, 2013 Nicolas Bertrand and 2022 Caleb Etemesi.
 */
bool ff_vive_j2km_coding_note(uint64_t ctx, uint64_t reason, uint64_t a, uint64_t b)
{
    AVCodecContext *avctx = ((Jpeg2000DecoderContext *)(uintptr_t)ctx)->avctx;
    switch (reason) {
    case 0: av_log(avctx, AV_LOG_ERROR, "Underflow while parsing the CAP marker\n"); break;
    case 1: av_log(avctx, AV_LOG_INFO, "This codestream uses the HT block coder.\n"); break;
    case 2: av_log(avctx, AV_LOG_ERROR, "Unknown CCap value.\n"); break;
    case 3: av_log(avctx, AV_LOG_ERROR, "MULTIHT set is not supported.\n"); break;
    case 4: av_log(avctx, AV_LOG_ERROR, "Codestream exceeds available precision (B > 31).\n"); break;
    case 5: av_log(avctx, AV_LOG_ERROR, "Insufficient space for COX\n"); break;
    case 6: av_log(avctx, AV_LOG_ERROR, "nreslevels %d is invalid\n", (int)a); break;
    case 7: av_log(avctx, AV_LOG_ERROR, "reduction_factor too large for this bitstream, max is %d\n", (int)a); break;
    case 8: av_log(avctx, AV_LOG_ERROR, "cblk size invalid\n"); break;
    case 9: av_log(avctx, AV_LOG_TRACE, "High Throughput jpeg 2000 codestream.\n"); break;
    case 10: av_log(avctx, AV_LOG_WARNING, "extra cblk styles %X\n", (unsigned)a); break;
    case 11: av_log(avctx, AV_LOG_WARNING, "Selective arithmetic coding bypass\n"); break;
    case 12: av_log(avctx, AV_LOG_ERROR, "PPx %d PPy %d invalid\n", (int)a, (int)b); break;
    case 13: av_log(avctx, AV_LOG_ERROR, "Insufficient space for COC\n"); break;
    case 14: av_log(avctx, AV_LOG_ERROR, "Invalid compno %d. There are %d components in the image.\n", (int)a, (int)b); break;
    case 15: av_log(avctx, AV_LOG_ERROR, "Insufficient space for COD\n"); break;
    case 16: av_log(avctx, AV_LOG_ERROR, "MCT %u with too few components (%d)\n", (unsigned)a, (int)b); break;
    case 17: av_log(avctx, AV_LOG_ERROR, "Invalid RGN header.\n"); break;
    }
    return true;
}

static int j2km_coding_result(Jpeg2000DecoderContext *s, uint64_t used, uint64_t status)
{
    static const int errors[] = { 0, AVERROR_INVALIDDATA, AVERROR(EINVAL), AVERROR_PATCHWELCOME };
    bytestream2_skipu(&s->g, used);
    return errors[status];
}

static int get_cap(Jpeg2000DecoderContext *s, Jpeg2000CodingStyle *c)
{
    uint8_t state[] = { s->isHT, s->Ccap15_b14_15, s->Ccap15_b12, s->Ccap15_b11, s->Ccap15_b05, s->HT_B };
    int left = bytestream2_get_bytes_left(&s->g);
    uint64_t used, status;
    av_assert0(vive_j2km_cap((uintptr_t)s, s->g.buffer, (size_t)left + AV_INPUT_BUFFER_PADDING_SIZE,
                             left, state, sizeof(state), &used, &status));
    s->isHT = state[0];
    s->Ccap15_b14_15 = state[1];
    s->Ccap15_b12 = state[2];
    s->Ccap15_b11 = state[3];
    s->Ccap15_b05 = state[4];
    s->HT_B = state[5];
    return j2km_coding_result(s, used, status);
}

static int j2km_read_coding(Jpeg2000DecoderContext *s, Jpeg2000CodingStyle *c,
                            uint8_t *properties, int specific)
{
    static const uint8_t layout[] = {
        offsetof(Jpeg2000CodingStyle, nreslevels), offsetof(Jpeg2000CodingStyle, nreslevels2decode),
        offsetof(Jpeg2000CodingStyle, log2_cblk_width), offsetof(Jpeg2000CodingStyle, log2_cblk_height),
        offsetof(Jpeg2000CodingStyle, cblk_style), offsetof(Jpeg2000CodingStyle, transform),
        offsetof(Jpeg2000CodingStyle, log2_prec_widths), offsetof(Jpeg2000CodingStyle, log2_prec_heights),
        offsetof(Jpeg2000CodingStyle, csty), offsetof(Jpeg2000CodingStyle, init),
        offsetof(Jpeg2000CodingStyle, prog_order), offsetof(Jpeg2000CodingStyle, nlayers),
        JPEG2000_MAX_RESLEVELS, offsetof(Jpeg2000CodingStyle, mct)
    };
    Jpeg2000CodingStyle tmp = { 0 };
    uint64_t used, status, reduction, lossless;
    av_assert0(vive_j2km_coding((uintptr_t)s, s->g.buffer, bytestream2_get_bytes_left(&s->g),
                                (uint8_t *)c, s->ncomponents * sizeof(*c),
                                (uint8_t *)&tmp, sizeof(tmp), properties, s->ncomponents,
                                layout, sizeof(layout), s->ncomponents, specific, s->reduction_factor,
                                !!(s->avctx->flags & AV_CODEC_FLAG_BITEXACT), HAVE_BIGENDIAN,
                                &used, &status, &reduction, &lossless));
    s->reduction_factor = reduction;
#if FF_API_CODEC_PROPS
FF_DISABLE_DEPRECATION_WARNINGS
    if (lossless)
        s->avctx->properties |= FF_CODEC_PROPERTY_LOSSLESS;
FF_ENABLE_DEPRECATION_WARNINGS
#endif
    return j2km_coding_result(s, used, status);
}

static int get_cod(Jpeg2000DecoderContext *s, Jpeg2000CodingStyle *c, const uint8_t *properties)
{
    return j2km_read_coding(s, c, (uint8_t *)properties, 0);
}

static int get_coc(Jpeg2000DecoderContext *s, Jpeg2000CodingStyle *c, uint8_t *properties)
{
    return j2km_read_coding(s, c, properties, 1);
}

static int get_rgn(Jpeg2000DecoderContext *s, int n)
{
    uint64_t used, status, component, shift;
    int left = bytestream2_get_bytes_left(&s->g);
    int in_tile = s->curtileno != -1;
    av_assert0(vive_j2km_roi((uintptr_t)s, s->g.buffer, (size_t)left + AV_INPUT_BUFFER_PADDING_SIZE,
                             left, s->ncomponents, in_tile && s->tile[s->curtileno].tp_idx,
                             &used, &status, &component, &shift));
    if (!status) {
        if (in_tile)
            s->tile[s->curtileno].comp[component].roi_shift = shift;
        else
            s->roi_shift[component] = shift;
    }
    return j2km_coding_result(s, used, status);
}

static int j2km_read_quantization(Jpeg2000DecoderContext *s, int n, Jpeg2000QuantStyle *q,
                                  uint8_t *properties, int specific)
{
    static const uint16_t layout[] = {
        offsetof(Jpeg2000QuantStyle, expn), offsetof(Jpeg2000QuantStyle, mant),
        offsetof(Jpeg2000QuantStyle, nguardbits), offsetof(Jpeg2000QuantStyle, quantsty),
        JPEG2000_MAX_DECLEVELS * 3
    };
    Jpeg2000QuantStyle tmp = { 0 };
    uint64_t used, status;
    av_assert0(vive_j2km_quantization((uintptr_t)s, s->g.buffer, bytestream2_get_bytes_left(&s->g),
                                      (uint8_t *)q, s->ncomponents * sizeof(*q),
                                      (uint8_t *)&tmp, sizeof(tmp), properties, s->ncomponents,
                                      (const uint8_t *)layout, sizeof(layout), n, s->ncomponents,
                                      specific, HAVE_BIGENDIAN, &used, &status));
    return j2km_coding_result(s, used, status);
}

static int get_qcd(Jpeg2000DecoderContext *s, int n, Jpeg2000QuantStyle *q, const uint8_t *properties)
{
    return j2km_read_quantization(s, n, q, (uint8_t *)properties, 0);
}

static int get_qcc(Jpeg2000DecoderContext *s, int n, Jpeg2000QuantStyle *q, uint8_t *properties)
{
    return j2km_read_quantization(s, n, q, properties, 1);
}
