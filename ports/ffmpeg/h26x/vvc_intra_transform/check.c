/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/vvc/intra.h"
#include "libavutil/frame.h"
#include "libavutil/log.h"

void stock_transform(VVCLocalContext *, TransformUnit *, int);
void candidate_transform(VVCLocalContext *, TransformUnit *, int);
int stock_palette(VVCLocalContext *, const TransformUnit *, TransformBlock *);
int candidate_palette(VVCLocalContext *, const TransformUnit *, TransformBlock *);

enum { PITCH = 80, COEFFS = MAX_TB_SIZE * MAX_TB_SIZE };
enum Call { LINE, BDPCM, JOINT, LMCS, ACT, ADD, WARNING, N_CALLS };
typedef struct {
    enum Call call;
    int arg[7];
} Event;

typedef struct {
    int coeffs[3][COEFFS];
    uint16_t pixels[3][PITCH * PITCH];
    TransformUnit tu;
    Event events[3 * (2 * MAX_TB_SIZE + 6) + 1];
    unsigned n;
    char warning[128];
} Result;

static Result original, actual, *active;
static VVCLocalContext local;
static VVCFrameContext frame;
static AVFrame image;
static SliceContext slice;
static VVCSPS sps;
static VVCPPS pps;
static H266RawSPS rsps;
static H266RawSliceHeader rsh;
static H266RawPictureHeader rph;
static CodingUnit cu;
static VVCScalingList matrices;
static uint8_t imf[32 * 32], ipm[32 * 32], cpm[32 * 32];
static VVCDSPContext native;
static unsigned total[N_CALLS], cases, palettes;
static int depth, lw, lh, trial;
static const char *scenario;

static void fail(const char *what)
{
    fprintf(stderr, "%s: %s, depth %d, %dx%d, trial %d\n",
            what, scenario, depth, 1 << lw, 1 << lh, trial);
    exit(1);
}

static int coeff_pos(const int *p)
{
    for (int i = 0; i < 3; i++) {
        uintptr_t offset = (uintptr_t)p - (uintptr_t)active->coeffs[i];
        if (offset < sizeof(active->coeffs[i]))
            return i * COEFFS + offset / sizeof(*p);
    }
    fail("unexpected coefficient address");
    return 0;
}

static int pixel_pos(const uint8_t *p)
{
    for (int i = 0; i < 3; i++) {
        uintptr_t offset = (uintptr_t)p - (uintptr_t)active->pixels[i];
        if (offset < sizeof(active->pixels[i]))
            return i * sizeof(active->pixels[i]) + offset;
    }
    fail("unexpected pixel address");
    return 0;
}

static void record(Event event)
{
    if (active->n == FF_ARRAY_ELEMS(active->events))
        fail("callback trace overflow");
    active->events[active->n++] = event;
}

#define LINE_FN(K, L) \
static void line_##K##_##L(int *p, ptrdiff_t step, size_t nz) \
{ \
    record((Event){ LINE, { K, L, coeff_pos(p), step, nz } }); \
    native.itx.itx[K][L-1](p, step, nz); \
}
#define LINE_SIZES(K) LINE_FN(K, 1) LINE_FN(K, 2) LINE_FN(K, 3) LINE_FN(K, 4) LINE_FN(K, 5) LINE_FN(K, 6)
LINE_SIZES(0)
LINE_SIZES(1)
LINE_SIZES(2)
#define LINE_ROW(K) { line_##K##_1,line_##K##_2,line_##K##_3,line_##K##_4,line_##K##_5,line_##K##_6 }
static void (*const lines[3][6])(int *, ptrdiff_t, size_t) = {
    LINE_ROW(0), LINE_ROW(1), LINE_ROW(2)
};

static void bdpcm(int *p, int w, int h, int v, int range)
{
    record((Event){ BDPCM, { coeff_pos(p), w, h, v, range } });
    native.itx.transform_bdpcm(p, w, h, v, range);
}

static void joint(int *dst, const int *src, int w, int h, int sign, int shift)
{
    record((Event){ JOINT, { coeff_pos(dst), coeff_pos(src), w, h, sign, shift } });
    native.itx.pred_residual_joint(dst, src, w, h, sign, shift);
}

static void lmcs(VVCLocalContext *lc, int *p, int w, int h, int x, int y)
{
    record((Event){ LMCS, { coeff_pos(p), w, h, x, y } });
    native.intra.lmcs_scale_chroma(lc, p, w, h, x, y);
}

static void act(int *y, int *u, int *v, int w, int h)
{
    record((Event){ ACT, { coeff_pos(y), coeff_pos(u), coeff_pos(v), w, h } });
    native.itx.adaptive_color_transform(y, u, v, w, h);
}

static void add(uint8_t *dst, const int *p, int w, int h, ptrdiff_t stride)
{
    record((Event){ ADD, { pixel_pos(dst), coeff_pos(p), w, h, stride } });
    native.itx.add_residual(dst, p, w, h, stride);
}

static void log_message(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        record((Event){ WARNING, { level } });
        vsnprintf(active->warning, sizeof(active->warning), fmt, args);
    }
}

static void init_depth(void)
{
    sps.bit_depth = depth;
    sps.log2_transform_range = 15;
    sps.qp_bd_offset = 6 * (depth - 8);
    sps.min_cb_log2_size_y = 2;
    sps.ctb_size_y = 64;
    sps.pixel_shift = depth > 8;
    sps.r = &rsps;
    pps.min_cb_width = 32;
    frame.ps.sps = &sps;
    frame.ps.pps = &pps;
    frame.ps.ph.r = &rph;
    frame.tab.imf = imf;
    frame.tab.ipm = ipm;
    frame.tab.cpm[0] = cpm;
    frame.frame = &image;
    slice.sh.r = &rsh;
    local.fc = &frame;
    local.cu = &cu;
    local.sc = &slice;
    local.lmcs.chroma_scale = 2563;
    ff_vvc_dsp_init(&native, depth);
    frame.vvcdsp = native;
    for (int k = 0; k < 3; k++)
        for (int l = 0; l < 6; l++)
            if (native.itx.itx[k][l])
                frame.vvcdsp.itx.itx[k][l] = lines[k][l];
    frame.vvcdsp.itx.transform_bdpcm = bdpcm;
    frame.vvcdsp.itx.pred_residual_joint = joint;
    frame.vvcdsp.itx.adaptive_color_transform = act;
    frame.vvcdsp.itx.add_residual = add;
    frame.vvcdsp.intra.lmcs_scale_chroma = lmcs;
}

enum Mode { DCT, SKIP, PCM, MTS, IMPLICIT, SBT, LFNST, JOINT_CHROMA, COLOUR, MISSING_APS };
static const char *names[] = { "DCT", "skip", "BDPCM", "MTS", "implicit MTS", "SBT",
                              "LFNST", "joint chroma", "ACT", "missing APS" };

static void setup(enum Mode mode)
{
    const int w = 1 << lw, h = 1 << lh;
    TransformUnit *tu = &original.tu;
    memset(tu, 0, sizeof(*tu));
    memset(&cu, 0, sizeof(cu));
    scenario = names[mode];
    /* Select all-plane, luma-only and chroma-only transform-unit layouts. */
    int first = 0, count = 3;
    if (mode != COLOUR && (trial % 4 == 1 || w == 1 || h == 1))
        count = 1;
    else if (mode != COLOUR && trial % 4 == 2)
        first = 1, count = 2;
    if (mode == JOINT_CHROMA) {
        first = trial & 1;
        count = 3 - first;
    }
    tu->nb_tbs = count;
    tu->width = cu.cb_width = w;
    tu->height = cu.cb_height = h;
    tu->x0 = cu.x0 = 8;
    tu->y0 = cu.y0 = 8;
    cu.pred_mode = mode == SBT || (mode == DCT && (trial & 1)) ? MODE_INTER : MODE_INTRA;
    cu.act_enabled_flag = mode == COLOUR;
    cu.mts_idx = mode == MTS ? 1 + trial % 4 : 0;
    cu.sbt_flag = mode == SBT;
    cu.sbt_horizontal_flag = trial & 1;
    cu.sbt_pos_flag = (trial >> 1) & 1;
    cu.isp_split_type = mode == IMPLICIT && (trial & 1) ? ISP_VER_SPLIT : ISP_NO_SPLIT;
    cu.lfnst_idx = mode == LFNST ? 1 + (trial & 1) : 0;
    cu.intra_pred_mode_y = trial & 1 ? INTRA_VERT : INTRA_HORZ;
    cu.intra_pred_mode_c = mode == LFNST && (trial & 2) ? INTRA_LT_CCLM :
                           trial & 1 ? INTRA_HORZ : INTRA_VERT;
    memset(imf, mode == LFNST && trial % 5 == 4, sizeof(imf));
    memset(cpm, trial % 3 == 0 ? MODE_IBC : MODE_INTRA, sizeof(cpm));
    memset(ipm, INTRA_VDIAG, sizeof(ipm));
    rsps.sps_mts_enabled_flag = mode == IMPLICIT || mode == SBT || mode == MTS;
    rsps.sps_explicit_mts_intra_enabled_flag = mode == MTS;
    rsps.sps_min_qp_prime_ts = trial & 3;
    rsps.sps_scaling_matrix_for_lfnst_disabled_flag = trial % 3 == 0;
    rsps.sps_scaling_matrix_for_alternative_colour_space_disabled_flag = trial % 4 == 1;
    rsps.sps_scaling_matrix_designated_colour_space_flag = (trial >> 1) & 1;
    rsh.sh_explicit_scaling_list_used_flag = mode == MISSING_APS || !(trial & 1);
    rsh.sh_dep_quant_used_flag = (trial >> 1) & 1;
    rsh.sh_lmcs_used_flag = mode == JOINT_CHROMA || (trial & 1);
    rph.ph_chroma_residual_scale_flag = 1;
    rph.ph_joint_cbcr_sign_flag = (trial >> 1) & 1;
    rph.ph_scaling_list_aps_id = 5;
    frame.ps.sl = mode == MISSING_APS ? NULL : &matrices;
    tu->joint_cbcr_residual_flag = mode == JOINT_CHROMA;
    tu->coded_flag[0] = 1;
    tu->coded_flag[CB] = mode != JOINT_CHROMA || trial % 3 != 0;
    tu->coded_flag[CR] = mode != JOINT_CHROMA || trial % 3 != 1;
    static const int qps[] = { -12, 0, 17, 28, 37, 51, 62, 63 };
    for (int i = 0; i < 4; i++)
        cu.qp[i] = qps[(trial + 3 * i) % FF_ARRAY_ELEMS(qps)];
    for (int c = 0; c < 3; c++) {
        cu.bdpcm_flag[c] = mode == PCM;
        cu.apply_lfnst_flag[c] = mode == LFNST;
        int sub = c && mode != COLOUR && lw >= 2 && lh >= 2 && trial % 3 == 1 &&
                  (mode != LFNST || (lw >= 3 && lh >= 3));
        sps.hshift[c] = sps.vshift[c] = sub;
        image.linesize[c] = PITCH << sps.pixel_shift;
        for (int i = 0; i < PITCH * PITCH; i++)
            original.pixels[c][i] = (17 * i + 65 * c + trial) & ((1 << depth) - 1);
        memset(original.coeffs[c], 0, sizeof(original.coeffs[c]));
    }
    for (int i = 0; i < count; i++) {
        int c = first + i;
        TransformBlock *tb = &tu->tbs[i];
        tb->x0 = cu.x0;
        tb->y0 = cu.y0;
        tb->log2_tb_width = lw - sps.hshift[c];
        tb->log2_tb_height = lh - sps.vshift[c];
        tb->tb_width = 1 << tb->log2_tb_width;
        tb->tb_height = 1 << tb->log2_tb_height;
        tb->c_idx = c;
        tb->has_coeffs = mode == JOINT_CHROMA && c ? c == (tu->coded_flag[CB] ? CB : CR) :
                         !(trial == 6 && c != 1);
        tb->ts = mode == SKIP || mode == PCM;
        int nl = mode == LFNST ? 4 : mode == MTS || mode == IMPLICIT || mode == SBT ? 16 : 32;
        tb->max_scan_x = trial == 0 && mode != LFNST ? 0 : FFMIN(tb->tb_width, nl) - 1;
        tb->max_scan_y = trial == 0 && mode != LFNST ? 0 : FFMIN(tb->tb_height, nl) - 1;
        if (trial % 3 == 2 && mode != LFNST) {
            tb->min_scan_x = tb->max_scan_x / 3;
            tb->min_scan_y = tb->max_scan_y / 2;
        }
        for (int y = tb->min_scan_y; tb->has_coeffs && y <= tb->max_scan_y; y++)
            for (int x = tb->min_scan_x; x <= tb->max_scan_x; x++) {
                int v = (29 * x + 47 * y + 11 * trial + 7 * c + 1) % 167 - 83;
                original.coeffs[c][y * tb->tb_width + x] = (x + y + c) % 5 == 4 ? 0 : v;
            }
    }
    actual.tu = original.tu;
    memcpy(actual.coeffs, original.coeffs, sizeof(actual.coeffs));
    memcpy(actual.pixels, original.pixels, sizeof(actual.pixels));
}

static void activate(Result *r)
{
    active = r;
    r->n = 0;
    r->warning[0] = 0;
    for (int i = 0; i < r->tu.nb_tbs; i++)
        r->tu.tbs[i].coeffs = r->coeffs[r->tu.tbs[i].c_idx];
    for (int c = 0; c < 3; c++)
        image.data[c] = (uint8_t *)r->pixels[c];
}

static void compare_blocks(void)
{
    for (int i = 0; i < original.tu.nb_tbs; i++)
        if (memcmp(&original.tu.tbs[i], &actual.tu.tbs[i], offsetof(TransformBlock, coeffs)))
            fail("transform-block metadata differs");
}

static void run_case(enum Mode mode)
{
    setup(mode);
    for (int ch = 0; ch <= 1; ch++) {
        activate(&original);
        stock_transform(&local, &original.tu, ch);
        activate(&actual);
        candidate_transform(&local, &actual.tu, ch);
        compare_blocks();
        if (original.n != actual.n || memcmp(original.events, actual.events, original.n * sizeof(Event)))
            fail("ordered DSP callback arguments differ");
        if (strcmp(original.warning, actual.warning))
            fail("warning differs");
        if (memcmp(original.coeffs, actual.coeffs, sizeof(actual.coeffs)))
            fail("coefficient storage differs");
        if (memcmp(original.pixels, actual.pixels, sizeof(actual.pixels)))
            fail("reconstructed planes differ");
        for (unsigned i = 0; i < original.n; i++)
            total[original.events[i].call]++;
        cases++;
    }
}

int main(void)
{
    /* Opening the decoder initializes the default scaling matrix used by stock. */
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_VVC);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    if (avcodec_open2(ctx, codec, NULL) < 0) return 1;
    avcodec_free_context(&ctx);
    av_log_set_callback(log_message);
    for (int i = 0; i < SL_MAX_ID; i++)
        for (int j = 0; j < 64; j++)
            matrices.scaling_matrix_rec[i][j] = 1 + (19 * i + 3 * j) % 127;
    for (int i = 0; i < SL_MAX_ID - SL_START_16x16; i++)
        matrices.scaling_matrix_dc_rec[i] = 233 - 3 * i;

    for (depth = 8; depth <= 12; depth += 2) {
        init_depth();
        for (lw = 0; lw <= 6; lw++)
            for (lh = 0; lh <= 6; lh++) {
                if ((!lw || !lh) && (lw + lh < 4 || lw + lh > 5)) continue;
                for (trial = 0; trial < 8; trial++) {
                    run_case(DCT);
                    if (lw < 2 || lh < 2) continue;
                    if (lw <= 5 && lh <= 5) {
                        run_case(SKIP);
                        run_case(PCM);
                    }
                    run_case(MISSING_APS);
                    run_case(JOINT_CHROMA);
                    run_case(COLOUR);
                    if (lw <= 5 && lh <= 5) {
                        run_case(MTS);
                        run_case(IMPLICIT);
                        run_case(SBT);
                    }
                    if (abs(lw - lh) <= 3) run_case(LFNST);
                }
            }
        lw = 4;
        lh = 3;
        for (trial = 0; trial < 8; trial++) {
            setup(trial & 1 ? SKIP : COLOUR);
            scenario = "palette";
            for (int qp = -sps.qp_bd_offset; qp <= 63 + sps.qp_bd_offset; qp++) {
                for (int i = 0; i < 4; i++) cu.qp[i] = qp;
                for (int i = 0; i < original.tu.nb_tbs; i++) {
                    int a = stock_palette(&local, &original.tu, &original.tu.tbs[i]);
                    int b = candidate_palette(&local, &actual.tu, &actual.tu.tbs[i]);
                    if (a != b) fail("palette scale differs");
                    compare_blocks();
                    palettes++;
                }
            }
        }
    }
    printf("%u transform calls, %u palette calls; native calls: line=%u bdpcm=%u joint=%u lmcs=%u act=%u add=%u warnings=%u\n",
           cases, palettes, total[LINE], total[BDPCM], total[JOINT], total[LMCS], total[ACT], total[ADD], total[WARNING]);
    return 0;
}
