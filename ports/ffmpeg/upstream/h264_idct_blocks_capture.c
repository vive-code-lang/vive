/* Private decoder relink. Each record identifies a real checked call and, for
 * a grouped call, classifies the selected leaves from its actual input. */
#include "h264_idct.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

ViveH264IDCT vive_traced_h264_idct_add, vive_traced_h264_idct_dc_add;
ViveH264Block vive_traced_h264_idct_block;
ViveH264Group vive_traced_h264_idct_group;

static void record(int kind, int depth, int full, int dc, int skipped)
{
    static FILE *file;
    uint8_t r[5] = {kind, depth, full, dc, skipped};
    if (!file)
        file = fopen(getenv("VIVE_IDCT_CAPTURE_FILE"), "wb");
    if (!file || fwrite(r, sizeof r, 1, file) != 1)
        abort();
}

#define RECORD_4(NAME, DC)                                                    \
bool vive_h264_idct_ ## NAME(uint8_t *p, size_t n, uint8_t *b, size_t m,       \
                              uint64_t s, uint64_t *w)                         \
{                                                                             \
    if (!vive_traced_h264_idct_ ## NAME(p, n, b, m, s, w) || *w != 16)        \
        abort();                                                              \
    record(DC, 8, !DC, DC, 0);                                                \
    return true;                                                              \
}
RECORD_4(add, 0)
RECORD_4(dc_add, 1)

bool vive_h264_idct_block(uint8_t *p, size_t n, uint8_t *b, size_t m,
                          uint64_t stride, uint64_t depth, uint64_t side,
                          uint64_t mode, uint64_t *samples)
{
    if (!vive_traced_h264_idct_block(p, n, b, m, stride, depth, side, mode, samples) ||
        *samples != side * side)
        abort();
    if (mode == 2)
        record(side == 4 ? 12 : 13, depth, 0, 0, 0);
    else {
        int dc = mode == 1 || mode == 5 || mode == 6;
        record((side == 8 ? 2 : 0) + dc, depth, !dc, dc, 0);
    }
    return true;
}

bool vive_h264_idct_group(uint8_t *p, size_t n, uint8_t *b, size_t m,
                          const uint8_t *offsets, size_t no, const uint8_t *nnz, size_t nn,
                          uint64_t stride, uint64_t depth, uint64_t policy, uint64_t *samples)
{
    static const uint8_t scan[16] = {12,13,20,21,14,15,22,23,28,29,36,37,30,31,38,39};
    const unsigned kind = policy == 5 ? 3 : policy & 7;
    const int packed10 = policy >= 24;
    const int paired = packed10 ? kind == 1 || kind >= 3 : policy == 5 || (policy >= 16 && (kind < 2 || kind == 3));
    const int side = kind == 2 ? 8 : 4, step = kind == 2 ? 4 : 1;
    const int blocks = kind < 3 ? 16 : kind == 4 ? 8 : 4, unit = 1 + (depth > 8);
    int full = 0, dc = 0, skipped = 0;
    for (int i = 0; i < blocks; i += step) {
        uint32_t first = 0;
        memcpy(&first, b + i * 32 * unit, 2 * unit);
        int index = scan[i + (kind == 4 && i >= 4 ? 4 : 0)];
        int nnzc = nnz[index];
        if (paired)
            nnzc += nnz[index ^ 1];
        if ((paired && kind == 0) || (packed10 && (kind == 0 || kind == 2))) {
            if (nnzc) full++;
            else skipped++;
        } else if (policy >= 16 && !packed10 && kind == 4) {
            if (nnzc || first) full++;
            else skipped++;
        } else if (kind == 0 || kind == 2) {
            if (!nnzc) skipped++;
            else if (nnzc == 1 && first) dc++;
            else full++;
        } else {
            if (nnzc) full++;
            else if (first) dc++;
            else skipped++;
        }
    }
    if (!vive_traced_h264_idct_group(p, n, b, m, offsets, no, nnz, nn,
                                    stride, depth, policy, samples) ||
        *samples != (uint64_t)(full + dc) * side * side)
        abort();
    record(4 + kind, depth, full, dc, skipped);
    return true;
}

ViveH264LumaDC vive_traced_h264_idct_luma_dc;
ViveH264ChromaDC vive_traced_h264_idct_chroma_dc;

bool vive_h264_idct_luma_dc(uint8_t *dst, size_t dn, const uint8_t *src, size_t sn,
                           uint64_t depth, uint64_t qmul, uint64_t *count)
{
    if (!vive_traced_h264_idct_luma_dc(dst, dn, src, sn, depth, qmul, count) || *count != 16)
        abort();
    record(9, depth, 0, 0, 0);
    return true;
}

bool vive_h264_idct_chroma_dc(uint8_t *block, size_t n, uint64_t depth, uint64_t rows,
                             uint64_t qmul, uint64_t *count)
{
    if (!vive_traced_h264_idct_chroma_dc(block, n, depth, rows, qmul, count) || *count != 2 * rows)
        abort();
    record(rows == 2 ? 10 : 11, depth, 0, 0, 0);
    return true;
}
