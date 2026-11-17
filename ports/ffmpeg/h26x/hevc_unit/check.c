/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile the unmodified translation unit from each configured FFmpeg tree.
 * Only the external operations below are observed. In particular, the cross
 * prediction entropy reader runs against a real initialized CABAC context. */
#define ff_hevc_set_neighbour_available trace_neighbours
#define ff_hevc_hls_residual_coding trace_residual
#define ff_hevc_set_qPy trace_update_qp
#define ff_hevc_cu_qp_delta_abs trace_abs
#define ff_hevc_cu_qp_delta_sign_flag trace_sign
#define ff_hevc_cu_chroma_qp_offset_flag trace_chroma
#define ff_hevc_cu_chroma_qp_offset_idx trace_index
#include "libavcodec/hevc/hevcdec.c"

#include <stdio.h>

static HEVCContext context;
static HEVCLocalContext local;
static HEVCLayerContext layer;
static HEVCSPS sps;
static HEVCPPS pps;
static HEVCFrame picture;
static AVFrame frame;
static uint8_t planes[3][96 * 256];
static int trial, magnitude, sign_bit, chroma_flag;

void trace_neighbours(HEVCLocalContext *lc, int x, int y, int w, int h, int ctb)
{
    printf(" N(%d,%d,%d,%d,%d)", x, y, w, h, ctb);
}

void trace_residual(HEVCLocalContext *lc, const HEVCPPS *ps, int x, int y,
                    int log_size, enum ScanType scan, int c)
{
    printf(" R(%d,%d,%d,%d,%d;%d,%d,%d,%d,%d)", c, x, y, log_size, scan,
           lc->qp_y, lc->tu.cu_qp_offset_cb, lc->tu.cu_qp_offset_cr,
           lc->tu.cross_pf, lc->tu.res_scale_val);
}

void trace_update_qp(HEVCLocalContext *lc, const HEVCLayerContext *l,
                     const HEVCPPS *ps, int x, int y, int log_size)
{
    printf(" Q(%d,%d,%d;%d,%d)", x, y, log_size, lc->tu.cu_qp_delta,
           lc->tu.is_cu_qp_delta_coded);
    lc->qp_y = 16 + lc->tu.cu_qp_delta;
}

int trace_abs(HEVCLocalContext *lc)   { printf(" abs"); return magnitude; }
int trace_sign(HEVCLocalContext *lc)  { printf(" sign"); return sign_bit; }
int trace_chroma(HEVCLocalContext *lc){ printf(" chroma"); return chroma_flag; }
int trace_index(HEVCLocalContext *lc, int last)
{
    printf(" index(%d)", last);
    return trial % (last + 1);
}

static void trace_add(unsigned log_size, uint8_t *dst, const int16_t *res, ptrdiff_t stride)
{
    const int16_t *luma = (const int16_t *)local.edge_emu_buffer;
    for (int c = 1; c <= 2; c++) {
        uintptr_t off = (uintptr_t)dst - (uintptr_t)planes[c];
        if (off < sizeof(planes[c])) {
            printf(" A(%d,%u,%zu,%td;%d)", c, log_size, (size_t)off, stride, local.tu.res_scale_val);
            for (unsigned i = 0; i < (1U << (2 * log_size)); i++)
                if (res[i] != (int16_t)((local.tu.res_scale_val * luma[i]) >> 3)) {
                    fprintf(stderr, "case %d, plane %d, wrong uncoded residual at %u\n", trial, c, i);
                    exit(2);
                }
            return;
        }
    }
    fprintf(stderr, "case %d, add-residual destination outside both chroma buffers\n", trial);
    exit(3);
}

#define WIDTH_CALLBACKS(lg) \
static void pred_##lg(HEVCLocalContext *lc, const HEVCPPS *p, int x, int y, int c) \
{ printf(" P(%d,%d,%d,%d)", c, x, y, lg); } \
static void add_##lg(uint8_t *dst, const int16_t *res, ptrdiff_t stride) \
{ trace_add(lg, dst, res, stride); }
WIDTH_CALLBACKS(2)
WIDTH_CALLBACKS(3)
WIDTH_CALLBACKS(4)
WIDTH_CALLBACKS(5)

static void diagnostic(void *opaque, int level, const char *fmt, va_list args)
{
    char text[192];
    vsnprintf(text, sizeof(text), fmt, args);
    text[strcspn(text, "\n")] = 0;
    printf(" log[%d](%s)", level, text);
}

static void run(int format, int log_size, int block, int intra, int mask)
{
    static const int modes[] = { 5, 6, 10, 14, 15, 21, 22, 26, 30, 31 };
    static const uint8_t input[96 + AV_INPUT_BUFFER_PADDING_SIZE] = {
        0x63, 0x41, 0xb5, 0x7e, 0x19, 0xc4, 0x7a, 0x80, 0x12, 0x93 };
    int offsets = trial % 5;
    int cb[] = { (mask >> 1) & 1, (mask >> 3) & 1 };
    int cr[] = { (mask >> 2) & 1, (mask >> 4) & 1 };
    int base_x = 8, base_y = 16;
    int x = base_x + 4 * (block & 1), y = base_y + 4 * (block >> 1);
    int result;

    sps.chroma_format_idc = format;
    sps.hshift[1] = sps.hshift[2] = format == 1 || format == 2;
    sps.vshift[1] = sps.vshift[2] = format == 1;
    sps.pixel_shift = (trial / 3) & 1;
    sps.qp_bd_offset = sps.pixel_shift ? 24 : 0;
    for (int c = 0; c < 3; c++) {
        const int step = 128 + c * 8;
        int flip = (trial / 5) & 1;
        frame.data[c] = planes[c] + (flip ? 95 * step : 0);
        frame.linesize[c] = flip ? -step : step;
    }
    local.cu.pred_mode = intra ? MODE_INTRA : MODE_INTER;
    local.cu.cu_transquant_bypass_flag = trial % 13 == 0;
    local.qp_y = 17;
    local.tu = (TransformUnit){ .cu_qp_delta = -9, .res_scale_val = -13, .cross_pf = 1,
        .intra_pred_mode = modes[trial % 10], .intra_pred_mode_c = modes[(trial / 3) % 10],
        .chroma_mode_c = trial % 3 ? 4 : 2, .is_cu_qp_delta_coded = trial % 7 == 0,
        .is_cu_chroma_qp_offset_coded = trial % 11 == 0, .cu_qp_offset_cb = -3,
        .cu_qp_offset_cr = 4 };
    pps.cross_component_prediction_enabled_flag = trial % 4 != 0;
    pps.cu_qp_delta_enabled_flag = trial % 3 != 0;
    pps.chroma_qp_offset_list_len_minus1 = offsets;
    context.sh.cu_chroma_qp_offset_enabled_flag = trial % 6 != 0;
    int edge = 25 + sps.qp_bd_offset / 2;
    const int qp_inputs[] = { 0, 1, edge, edge + 1, edge + 2, AVERROR_INVALIDDATA };
    magnitude = qp_inputs[(trial / 2) % FF_ARRAY_ELEMS(qp_inputs)];
    sign_bit = trial & 1;
    chroma_flag = (trial / 3) & 1;
    if (ff_init_cabac_decoder(&local.cc, input, 96) < 0)
        exit(4);
    for (size_t i = 0; i < sizeof(local.cabac_state); ++i)
        local.cabac_state[i] = (trial * 37 + i * 17) % 126;

    printf("%d fmt=%d lg=%d blk=%d intra=%d mask=%d", trial, format, log_size, block, intra, mask);
    result = hls_transform_unit(&local, &layer, &pps, &sps, x, y, base_x, base_y,
                                0, 8, 5, log_size, block, mask & 1, cb, cr);
    printf(" => %d qp=%d,%d,%d,%d,%d,%d cross=%d,%d cabac=%d,%d,%td\n", result,
           local.qp_y, local.tu.cu_qp_delta, local.tu.is_cu_qp_delta_coded,
           local.tu.cu_qp_offset_cb, local.tu.cu_qp_offset_cr, local.tu.is_cu_chroma_qp_offset_coded,
           local.tu.cross_pf, local.tu.res_scale_val, local.cc.low, local.cc.range,
           local.cc.bytestream - input);
    trial++;
}

int main(void)
{
    local.parent = &context;
    picture.f = &frame;
    context.cur_frame = &picture;
    pps.sps = &sps;
    sps.log2_ctb_size = 6;
    av_log_set_callback(diagnostic);
    for (int i = 0; i < 6; i++) {
        pps.cb_qp_offset_list[i] = i - 4;
        pps.cr_qp_offset_list[i] = 5 - i;
    }
    for (int i = 0; i < 32 * 32; i++)
        ((int16_t *)local.edge_emu_buffer)[i] = (int16_t)(i * 617 + 101);
#define INSTALL(lg) \
    context.hpc.intra_pred[lg-2] = pred_##lg; context.hevcdsp.add_residual[lg-2] = add_##lg;
    INSTALL(2)
    INSTALL(3)
    INSTALL(4)
    INSTALL(5)
    for (int format = 0; format < 4; format++)
        for (int log_size = 2; log_size <= 5; log_size++)
            for (int block = 0; block < 4; block++)
                for (int intra = 0; intra < 2; intra++)
                    for (int mask = 0; mask < (format == 0 ? 2 : format == 2 ? 32 : 8); mask++)
                        run(format, log_size, block, intra, mask);
    return 0;
}
