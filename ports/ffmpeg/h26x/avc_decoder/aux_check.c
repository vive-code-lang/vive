/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#define ff_h264_hl_decode_mb observe_mb
#include "libavcodec/h264dec.c"
#define h264_er_decode_mb checked_er
#define ff_h264_draw_horiz_band checked_band
#define avpriv_h264_has_num_reorder_frames checked_reorder_count
#define debug_green_metadata checked_green
#include "aux_adapter.h"
#undef h264_er_decode_mb
#undef ff_h264_draw_horiz_band
#undef avpriv_h264_has_num_reorder_frames
#undef debug_green_metadata
#undef ff_h264_hl_decode_mb

static H264Context h;
static H264SliceContext sl;
static AVCodecContext codec;
static AVFrame frame;
static int called, band[11];
static char logtext[1024];
static size_t logpos;
static void capture(void *ctx, int level, const char *fmt, va_list args)
{
    int n = vsnprintf(logtext + logpos, sizeof(logtext) - logpos, fmt, args);
    if (n > 0)
        logpos = FFMIN(logpos + n, sizeof(logtext) - 1);
}
void observe_mb(const H264Context *ctx, H264SliceContext *slice) { called++; }

static void callback(AVCodecContext *ctx, const AVFrame *f, int off[AV_NUM_DATA_POINTERS],
                     int y, int type, int height)
{
    memcpy(band, off, sizeof(int) * AV_NUM_DATA_POINTERS);
    band[8] = y; band[9] = type; band[10] = height;
    called++;
}

typedef struct ER {
    int count, x, y, index, mbaff, field;
    int8_t mb_ref[256], cache[40];
    uint8_t nz[120];
    int16_t motion[40][2];
    char message[160];
} ER;

static void observe_er(ER *out, unsigned i, int checked)
{
    int8_t mb_ref[256];
    memset(&sl, 0x52, sizeof(sl)); memset(mb_ref, 0x41, sizeof(mb_ref));
    h.cur_pic.ref_index[0] = mb_ref;
    sl.ref_count[0] = i % 3; sl.mb_mbaff = 1; sl.mb_field_decoding_flag = 1;
    for (int n = 0; n < 4; n++) {
        sl.ref_list[0][n].data[0] = (i >> (n + 1)) & 1 ? (uint8_t *)&sl : NULL;
        sl.ref_list[0][n].reference = (i >> n) & 3;
    }
    int mv[2][4][2] = { 0 };
    mv[0][0][0] = (int)i * 1907 - 65000; mv[0][0][1] = 972 - (int)i * 1549;
    logtext[logpos = 0] = 0; called = 0;
    (checked ? checked_er : h264_er_decode_mb)(&h, i % 4, 0, 0, &mv, i % 8, i / 8 % 8, 0, 0);
    out->count = called; out->x = sl.mb_x; out->y = sl.mb_y; out->index = sl.mb_xy;
    out->field = sl.mb_field_decoding_flag; out->mbaff = sl.mb_mbaff;
    memcpy(out->mb_ref, mb_ref, sizeof(mb_ref)); memcpy(out->nz, sl.non_zero_count_cache, sizeof(out->nz));
    memcpy(out->cache, sl.ref_cache[0], sizeof(out->cache)); memcpy(out->motion, sl.mv_cache[0], sizeof(out->motion));
    strcpy(out->message, logtext);
}

int main(void)
{
    av_log_set_callback(capture);
    h.avctx = &codec; h.slice_ctx = &sl; h.mb_stride = 8; h.cur_pic.f = &frame;
    codec.height = 32;
    unsigned observed_bands = 0;
    for (unsigned i = 0; i < 1024; i++) {
        ER a = { 0 }, b = { 0 };
        observe_er(&a, i, 0); observe_er(&b, i, 1);
        if (memcmp(&a, &b, sizeof(a))) {
            fprintf(stderr, "concealment differs at case %u\n", i);
            return 1;
        }
        h.picture_structure = 1 + i % 3; h.first_field = (i >> 2) & 1;
        codec.slice_flags = i & 8 ? SLICE_FLAG_ALLOW_FIELD : 0;
        codec.draw_horiz_band = i & 16 ? callback : NULL;
        codec.pix_fmt = i & 32 ? AV_PIX_FMT_YUV444P : AV_PIX_FMT_YUV420P;
        frame.linesize[0] = i & 64 ? -67 : 64; frame.linesize[1] = i & 128 ? 39 : -37;
        int y = (int)(i % 30) - 3, height = (int)(i % 13) + 1, original[11];
        memset(band, 0xff, sizeof(band)); called = 0;
        ff_h264_draw_horiz_band(&h, &sl, y, height);
        int n = called; memcpy(original, band, sizeof(band));
        memset(band, 0xff, sizeof(band)); called = 0;
        checked_band(&h, &sl, y, height);
        if (n != called || memcmp(original, band, sizeof(band))) {
            fprintf(stderr, "band differs at case %u\n", i);
            return 1;
        }
        observed_bands += called;
    }
    static const int rounding[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    int saved = fegetround();
    unsigned messages = 0;
    for (unsigned r = 0; r < FF_ARRAY_ELEMS(rounding); r++) {
        fesetround(rounding[r]);
        for (unsigned i = 0; i < 128; i++) {
            H264SEIGreenMetaData g = { .green_metadata_type = i % 3, .period_type = i & 3,
                .num_seconds = 7 * i, .num_pictures = i + 5, .percent_non_zero_macroblocks = i * 11,
                .percent_intra_coded_macroblocks = i * 73, .percent_six_tap_filtering = i + 81,
                .percent_alpha_point_deblocking_instance = i * 9, .xsd_metric_type = (i >> 1) & 1,
                .xsd_metric_value = i * 127 };
            char text[sizeof(logtext)] = { 0 };
            logtext[logpos = 0] = 0;
            debug_green_metadata(&g, NULL); strcpy(text, logtext);
            logtext[logpos = 0] = 0;
            checked_green(&g, NULL);
            if (strcmp(text, logtext)) {
                fprintf(stderr, "green metadata case %u/%u\n%s\n%s\n", r, i, text, logtext);
                return 1;
            }
            messages++;
        }
    }
    fesetround(saved);
    printf("1024 concealment histories, 1024 band choices (%u callbacks), and %u metadata reports matched stock\n",
           observed_bands, messages);
    return 0;
}
