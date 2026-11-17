/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct SVQ1VLCWork {
    uint64_t order[512], twin[512];
    uint32_t bins[256], stack[32][5];
} SVQ1VLCWork;
static VLCElem svq1_cells[8 + 176 + 196 + 632 + 1434];
static uint8_t svq1_roots[16 * 4];

bool ff_vive_svq1_materialize(uint64_t job, uint64_t book, uint64_t width, uint64_t unit,
                              uint64_t first, uint64_t big, uint64_t *next)
{
    SVQ1VLCWork *w = (SVQ1VLCWork *)(uintptr_t)job;
    const void *pairs;
    size_t size;
    if (book == 0) {
        pairs = ff_svq1_block_type_vlc; size = sizeof(ff_svq1_block_type_vlc);
    } else if (book == 1) {
        pairs = ff_mvtab; size = sizeof(ff_mvtab);
    } else if (book < 8) {
        pairs = ff_svq1_intra_multistage_vlc[book - 2]; size = sizeof(ff_svq1_intra_multistage_vlc[0]);
    } else if (book < 14) {
        pairs = ff_svq1_inter_multistage_vlc[book - 8]; size = sizeof(ff_svq1_inter_multistage_vlc[0]);
    } else if (book == 14) {
        pairs = ff_svq1_intra_mean_vlc; size = sizeof(ff_svq1_intra_mean_vlc);
    } else {
        pairs = ff_svq1_inter_mean_vlc; size = sizeof(ff_svq1_inter_mean_vlc);
    }
    return vive_svq1_book(pairs, size, (uint8_t *)w->order, sizeof(w->order), (uint8_t *)w->twin, sizeof(w->twin),
                          (uint8_t *)w->bins, sizeof(w->bins), (uint8_t *)w->stack, sizeof(w->stack),
                          (uint8_t *)svq1_cells, sizeof(svq1_cells), unit, width, first, big, next);
}

static void svq1_build_books(void)
{
    SVQ1VLCWork work;
    av_assert0(vive_svq1_tables((uintptr_t)&work, svq1_roots, sizeof(svq1_roots), HAVE_BIGENDIAN));
}

typedef struct SVQ1MotionPixels {
    HpelDSPContext *dsp;
    uint8_t *dst;
    const uint8_t *src;
    ptrdiff_t pitch;
} SVQ1MotionPixels;

bool ff_vive_svq1_motion_pixels(uint64_t job, uint64_t slot, uint64_t fx, uint64_t fy,
                                uint64_t dx, uint64_t dy, uint64_t sx, uint64_t sy)
{
    SVQ1MotionPixels *j = (SVQ1MotionPixels *)(uintptr_t)job;
    j->dsp->put_pixels_tab[slot][fx | (fy << 1)](j->dst + dx + (ptrdiff_t)dy * j->pitch,
            j->src + sx + (ptrdiff_t)sy * j->pitch, j->pitch, 16 >> slot);
    return true;
}

static int svq1_quantized_vector(GetBitContext *gb, uint8_t *dst, ptrdiff_t pitch, int inter, int buggy)
{
    const int8_t *const *code = inter ? ff_svq1_inter_codebooks : ff_svq1_intra_codebooks;
    uint64_t queue[63], invalid;
    uint8_t state[24] = {0};
    ptrdiff_t last = 15 * pitch, start = FFMIN(0, last);
    vive_ff_load_bits(state, gb);
    av_assert0(vive_svq1_block(gb->buffer, (gb->size_in_bits + 7u) / 8 + AV_INPUT_BUFFER_PADDING_SIZE,
        (const uint8_t *)svq1_cells, sizeof(svq1_cells), svq1_roots, sizeof(svq1_roots),
        (const uint8_t *)code[0], 96 * 8, (const uint8_t *)code[1], 96 * 16,
        (const uint8_t *)code[2], 96 * 32, (const uint8_t *)code[3], 96 * 64,
        state, sizeof(state), dst + start, FFABS(last) + 16, (uint8_t *)queue, sizeof(queue),
        -start, pitch, inter, buggy, HAVE_BIGENDIAN, &invalid));
    vive_ff_store_bits(gb, state);
    return invalid ? AVERROR_INVALIDDATA : 0;
}

static int svq1_decode_block_intra(GetBitContext *gb, uint8_t *pixels, ptrdiff_t pitch)
{
    return svq1_quantized_vector(gb, pixels, pitch, 0, 0);
}

static int svq1_decode_delta_block(AVCodecContext *avctx, HpelDSPContext *hdsp, GetBitContext *gb,
                                   uint8_t *current, uint8_t *previous, ptrdiff_t pitch, svq1_pmv *motion,
                                   int x, int y, int width, int height, int buggy)
{
    SVQ1MotionPixels job = { hdsp, current, previous, pitch };
    uint8_t state[24] = {0}, temp[8];
    uint64_t bad, residual;
    ptrdiff_t src_last = (height - 1) * pitch, dst_last = 15 * pitch;
    ptrdiff_t src_first = FFMIN(0, src_last), dst_first = FFMIN(0, dst_last);
    vive_ff_load_bits(state, gb);
    av_assert0(vive_svq1_delta((uintptr_t)&job, gb->buffer, (gb->size_in_bits + 7u) / 8 + AV_INPUT_BUFFER_PADDING_SIZE,
        (const uint8_t *)svq1_cells, sizeof(svq1_cells), svq1_roots, sizeof(svq1_roots),
        previous + src_first, FFABS(src_last) + width, state, sizeof(state),
        (uint8_t *)motion, ((size_t)width / 8 + 3) * sizeof(*motion), temp, sizeof(temp),
        current + dst_first, FFABS(dst_last) + 16, -src_first, -dst_first, pitch, x, y, width, height,
        HAVE_BIGENDIAN, &bad, &residual));
    vive_ff_store_bits(gb, state);
    if (bad) return AVERROR_INVALIDDATA;
    return residual ? svq1_quantized_vector(gb, current, pitch, residual == 1, buggy) : 0;
}
