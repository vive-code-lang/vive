/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stddef.h>
#include <stdarg.h>
#include <stdio.h>
#include VIVE_TEST_HEVC_PS

static void message(void *context, int level, const char *format, va_list args)
{
    if (level <= av_log_get_level())
        vfprintf(stderr, format, args);
}

static void word(uint32_t n)
{
    fwrite(&n, sizeof(n), 1, stdout);
}

int main(void)
{
    HEVCParamSets ps = { 0 };
    AVCodecContext *ctx = avcodec_alloc_context3(NULL);
    HEVCSPS *sps = av_refstruct_allocz(sizeof(*sps));
    HEVCVPS *vps = av_refstruct_allocz(sizeof(*vps));
    uint32_t h[7];
    if (!ctx || !sps || !vps)
        return 1;
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(message);
    ps.sps_list[0] = sps;
    ps.vps_list[0] = vps;
    sps->vps = vps;
    vps->vps_max_layers = 3;
    sps->ctb_width = 5;
    sps->ctb_height = 4;
    sps->tb_mask = 3;
    sps->log2_ctb_size = 6;
    sps->log2_min_tb_size = 4;
    sps->log2_diff_max_min_coding_block_size = 3;
    while (fread(h, sizeof(h), 1, stdin) == 1) {
        const unsigned size = (h[0] + 7) / 8, slot = h[5];
        uint8_t *src = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        GetBitContext gb;
        const HEVCPPS *old = ps.pps_list[slot];
        if (!src || fread(src, 1, size, stdin) != size || init_get_bits(&gb, src, h[0]) < 0)
            return 2;
        skip_bits_long(&gb, h[1]);
        sps->ptl.general_ptl.profile_idc = h[2];
        sps->bit_depth = h[3];
        sps->bit_depth_chroma = h[4];
        if (h[6])
            av_max_alloc(h[6] == 1 ? 1 : sizeof(HEVCPPS) + 512);
        int ret = ff_hevc_decode_nal_pps(&gb, ctx, &ps);
        av_max_alloc(INT_MAX);
        const HEVCPPS *p = ps.pps_list[slot];
        word(ret);
        word(get_bits_count(&gb));
        word(p != NULL);
        word(p == old);
        if (p) {
            word(p->sps == sps);
            word(offsetof(HEVCPPS, column_width));
            fwrite(p, 1, offsetof(HEVCPPS, column_width), stdout);
            word(p->num_tile_columns);
            fwrite(p->column_width, sizeof(*p->column_width), p->num_tile_columns, stdout);
            word(p->num_tile_rows);
            fwrite(p->row_height, sizeof(*p->row_height), p->num_tile_rows, stdout);
            fwrite(p->ctb_addr_rs_to_ts, sizeof(*p->ctb_addr_rs_to_ts), 20, stdout);
            word(p->data_size);
            fwrite(p->data, 1, p->data_size, stdout);
        }
        av_free(src);
    }
    ff_hevc_ps_uninit(&ps);
    avcodec_free_context(&ctx);
    return ferror(stdin) || fflush(stdout) != 0;
}
