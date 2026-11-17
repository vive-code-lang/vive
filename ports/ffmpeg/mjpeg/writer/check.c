/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavutil/mem.h"
#include "libavcodec/mjpegenc_common.c"
#define ff_mjpeg_add_icc_profile_size   checked_capacity
#define ff_mjpeg_init_hvsample          checked_sampling
#define ff_mjpeg_encode_picture_header  checked_header
#define ff_mjpeg_escape_FF              checked_escape
#define ff_mjpeg_build_huffman_codes    checked_codes
#define ff_mjpeg_encode_picture_trailer checked_trailer
#define ff_mjpeg_encode_dc              checked_dc
#define ff_mjpeg_encode_check_pix_fmt   checked_range
#include "writer_adapter.h"
#undef ff_mjpeg_add_icc_profile_size
#undef ff_mjpeg_init_hvsample
#undef ff_mjpeg_encode_picture_header
#undef ff_mjpeg_escape_FF
#undef ff_mjpeg_build_huffman_codes
#undef ff_mjpeg_encode_picture_trailer
#undef ff_mjpeg_encode_dc
#undef ff_mjpeg_encode_check_pix_fmt

static unsigned rng = 0x4a504547;
static unsigned next(void)
{
    rng ^= rng << 13; rng ^= rng >> 17; return rng ^= rng << 5;
}

static void check_escape(unsigned id)
{
    uint8_t native[2080], checked[2080];
    PutBitContext a, b;
    int used = id % 991, start = id % 17, tail = id & 7;
    memset(native, 0xc5, sizeof(native));
    memcpy(checked, native, sizeof(native));
    init_put_bits(&a, native, sizeof(native)); init_put_bits(&b, checked, sizeof(checked));
    for (int i = 0; i < used + start; i++) {
        int v = id % 5 == 1 ? 255 : id % 5 == 2 ? 0 : (next() % 7 ? next() & 255 : 255);
        put_bits(&a, 8, v); put_bits(&b, 8, v);
    }
    if (tail) { put_bits(&a, tail, (1 << tail) - 1); put_bits(&b, tail, (1 << tail) - 1); }
    ff_mjpeg_escape_FF(&a, start);
    checked_escape(&b, start);
    av_assert0(put_bits_count(&a) == put_bits_count(&b));
    av_assert0(!memcmp(native, checked, sizeof(native)));
}

static void check_huffman(void)
{
    uint8_t bits[17] = {0}, symbols[256], size_a[256], size_b[256];
    uint16_t code_a[256], code_b[256];
    int free = 1, total = 0;
    for (int i = 1; i <= 16; i++) {
        free *= 2;
        int n = next() % (1 + FFMIN(FFMIN(free, 240 - total), 25));
        bits[i] = n; total += n; free -= n;
    }
    for (int i = 0; i < total; i++) symbols[i] = next();
    memset(size_a, 0x3a, sizeof(size_a)); memcpy(size_b, size_a, sizeof(size_a));
    memset(code_a, 0xeb, sizeof(code_a)); memcpy(code_b, code_a, sizeof(code_a));
    ff_mjpeg_build_huffman_codes(size_a, code_a, bits, symbols);
    checked_codes(size_b, code_b, bits, symbols);
    av_assert0(!memcmp(size_a, size_b, sizeof(size_a)) && !memcmp(code_a, code_b, sizeof(code_a)));
}

static void check_dc(void)
{
    uint8_t sizes[18], data_a[32], data_b[32];
    uint16_t codes[18];
    for (int i = 0; i < 18; i++) { sizes[i] = 6; codes[i] = next() & 63; }
    for (int value = -32767; value <= 32767; value++) {
        int prefix = (unsigned)value & 7;
        PutBitContext a, b;
        init_put_bits(&a, data_a, sizeof(data_a)); init_put_bits(&b, data_b, sizeof(data_b));
        if (prefix) { put_bits(&a, prefix, 1); put_bits(&b, prefix, 1); }
        ff_mjpeg_encode_dc(&a, value, sizes, codes);
        checked_dc(&b, value, sizes, codes);
        av_assert0(put_bits_count(&a) == put_bits_count(&b));
        flush_put_bits(&a); flush_put_bits(&b);
        av_assert0(!memcmp(data_a, data_b, put_bytes_output(&a)));
    }
}

static void check_capacity(AVCodecContext *ctx)
{
    const size_t lens[] = { 0, 1, 65518, 65519, 65520, 65519*255, 65519*255+1, SIZE_MAX };
    const size_t bases[] = { 0, 127, SIZE_MAX, SIZE_MAX-65537, SIZE_MAX-65536, SIZE_MAX-(65537*255) };
    AVFrame *f = av_frame_alloc();
    AVFrameSideData *sd = av_frame_new_side_data(f, AV_FRAME_DATA_ICC_PROFILE, 1);
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(lens); i++) {
        sd->size = lens[i];
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(bases); j++) {
            size_t a = bases[j], b = a;
            int l = ff_mjpeg_add_icc_profile_size(ctx, f, &a);
            int r = checked_capacity(ctx, f, &b);
            av_assert0(l == r && a == b);
        }
    }
    sd->size = 1;
    av_frame_free(&f);
}

static size_t check_header(AVCodecContext *ctx, MJpegContext *m, unsigned id)
{
    static const enum AVPixelFormat yuv[] = { AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUVJ444P,
        AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUVJ422P, AV_PIX_FMT_YUV444P, AV_PIX_FMT_YUVJ420P };
    static const enum AVPixelFormat rgb[] = { AV_PIX_FMT_BGR0, AV_PIX_FMT_BGRA, AV_PIX_FMT_BGR24 };
    const size_t profiles[] = { 0, 1, 13, 65518, 65519, 65520, 131039 };
    AVFrame *f = av_frame_alloc();
    uint16_t mx[2][64];
    uint8_t order[64];
    const int lossless = id % 3 == 1, amv = id % 3 == 2;
    size_t size = id % 29 ? id % 250 : profiles[id % FF_ARRAY_ELEMS(profiles)];
    if (size) {
        AVFrameSideData *icc = av_frame_new_side_data(f, AV_FRAME_DATA_ICC_PROFILE, size);
        for (size_t i = 0; i < size; i++) icc->data[i] = (i * 17 + id) & 255;
    }
    ctx->codec_id = lossless ? AV_CODEC_ID_LJPEG : amv ? AV_CODEC_ID_AMV : AV_CODEC_ID_MJPEG;
    ctx->pix_fmt = lossless && id & 1 ? rgb[id / 3 % 3] : yuv[(id / 3) % FF_ARRAY_ELEMS(yuv)];
    ctx->flags = id & 4 ? AV_CODEC_FLAG_BITEXACT : 0;
    ctx->color_range = (id / 6) % 3;
    ctx->strict_std_compliance = (int)(id % 5) - 2;
    ctx->width = 1 + next() % 2048; ctx->height = 1 + next() % 2048;
    ctx->sample_aspect_ratio = (AVRational){ (int)(id % 7 ? next() % 99999 : 0),
                                              (int)(id % 9 ? next() % 79999 : -1) };
    av_assert0(ff_mjpeg_encode_check_pix_fmt(ctx) == checked_range(ctx));
    int ha[4], hb[4], va[4], vb[4];
    memset(ha, 0xc2, sizeof(ha)); memcpy(hb, ha, sizeof(ha));
    memset(va, 0xe5, sizeof(va)); memcpy(vb, va, sizeof(va));
    ff_mjpeg_init_hvsample(ctx, ha, va); checked_sampling(ctx, hb, vb);
    av_assert0(!memcmp(ha, hb, sizeof(ha)) && !memcmp(va, vb, sizeof(va)));
    m->huffman = id % 2 ? HUFFMAN_TABLE_OPTIMAL : HUFFMAN_TABLE_DEFAULT;
    m->force_duplicated_matrix = id % 4 == 3;
    for (int i = 0; i < 64; i++) {
        order[i] = (i * 13 + id) % 64;
        mx[0][i] = 1 + next() % 255;
        mx[1][i] = id % 4 ? mx[0][i] : 1 + next() % 255;
    }
    size_t capacity = size + 4096;
    uint8_t *data[2] = { av_mallocz(capacity), av_mallocz(capacity) };
    int lengths[2];
    for (int side = 0; side < 2; side++) {
        PutBitContext pb;
        init_put_bits(&pb, data[side], capacity);
        if (id & 7) put_bits(&pb, id & 7, 1);
        (side ? checked_header : ff_mjpeg_encode_picture_header)(ctx, &pb, f, lossless ? NULL : m,
            order, lossless ? 1 + id % 3 : 0, mx[0], mx[1], !!(id & 2));
        lengths[side] = put_bits_count(&pb);
        put_bits(&pb, 3, 5);
        (side ? checked_escape : ff_mjpeg_escape_FF)(&pb, (lengths[side] + 7) / 8);
        (side ? checked_trailer : ff_mjpeg_encode_picture_trailer)(&pb, 0);
        flush_put_bits(&pb);
        lengths[side] += 8 * put_bytes_output(&pb);
    }
    av_assert0(lengths[0] == lengths[1] && !memcmp(data[0], data[1], capacity));
    av_free(data[0]); av_free(data[1]); av_frame_free(&f);
    return size;
}

int main(void)
{
    AVCodecContext *ctx = avcodec_alloc_context3(NULL);
    MJpegContext m = {0};
    size_t profile_bytes = 0;
    memcpy(m.bits_dc_luminance, ff_mjpeg_bits_dc_luminance, 17);
    memcpy(m.bits_dc_chrominance, ff_mjpeg_bits_dc_chrominance, 17);
    memcpy(m.bits_ac_luminance, ff_mjpeg_bits_ac_luminance, 17);
    memcpy(m.bits_ac_chrominance, ff_mjpeg_bits_ac_chrominance, 17);
    for (int i = 0; i < 256; i++) {
        m.val_ac_luminance[i] = (i * 19 + 37) & 255;
        m.val_ac_chrominance[i] = (i * 23 + 3) & 255;
    }
    for (int i = 0; i < 12; i++) {
        m.val_dc_luminance[i] = 11 - i;
        m.val_dc_chrominance[i] = (i + 1) % 12;
    }
    av_log_set_level(AV_LOG_QUIET);
    check_capacity(ctx); check_dc();
    for (unsigned id = 0; id < 4096; id++) {
        check_escape(id); check_huffman();
        profile_bytes += check_header(ctx, &m, id);
    }
    avcodec_free_context(&ctx);
    printf("4096 header, stuffing and Huffman cases; 65535 signed DC values; 48 ICC capacity boundaries; "
           "%zu profile bytes supplied\n", profile_bytes);
    return 0;
}
