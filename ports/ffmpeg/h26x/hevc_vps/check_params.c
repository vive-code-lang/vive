/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/hevc/ps.c"

/* Include the configured translation unit to call the same private PTL/HRD
 * routines as the decoder, with the same reader and structure layout. */
static unsigned serial;

static void diagnostic(void *opaque, int level, const char *fmt, va_list args)
{
    fprintf(stderr, "%u %d ", serial, level);
    vfprintf(stderr, fmt, args);
}

static void observe(int status, GetBitContext *gb, size_t size)
{
    const int32_t header[] = { status, get_bits_count(gb), (int32_t)size };
    fwrite(header, sizeof(header), 1, stdout);
}

static void check_vps(GetBitContext *gb, AVCodecContext *ctx, HEVCParamSets *ps,
                      int options, unsigned max_alloc)
{
    const unsigned id = show_bits(gb, 4);
    if (!(options & 1))
        ff_hevc_ps_uninit(ps);
    uintptr_t before = (uintptr_t)ps->vps_list[id];
    if ((options & 2) && before && !ps->sps_list[0]) {
        HEVCSPS *sps = av_refstruct_allocz(sizeof(*sps));
        HEVCPPS *pps = av_refstruct_allocz(sizeof(*pps));
        sps->vps_id = id;
        pps->sps_id = 0;
        ps->sps_list[0] = sps;
        ps->pps_list[0] = pps;
    }
    ctx->err_recognition = options & 4 ? AV_EF_EXPLODE : 0;
    if (max_alloc)
        av_max_alloc(max_alloc);
    int ret = ff_hevc_decode_nal_vps(gb, ctx, ps);
    if (max_alloc)
        av_max_alloc(INT_MAX);
    const HEVCVPS *vps = ps->vps_list[id];
    uint32_t state[] = { 0, before && before == (uintptr_t)vps,
                         !!ps->sps_list[0], !!ps->pps_list[0] };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(ps->vps_list); ++i)
        state[0] |= (unsigned)!!ps->vps_list[i] << i;
    if (!vps) {
        observe(ret, gb, sizeof(state));
        fwrite(state, sizeof(state), 1, stdout);
        return;
    }
    HEVCVPS snapshot;
    memcpy(&snapshot, vps, sizeof(snapshot));
    snapshot.hdr = NULL;
    snapshot.data = NULL;
    size_t hrd_bytes = (size_t)vps->vps_num_hrd_parameters * sizeof(*vps->hdr);
    observe(ret, gb, sizeof(state) + sizeof(snapshot) + hrd_bytes + vps->data_size);
    fwrite(state, sizeof(state), 1, stdout);
    fwrite(&snapshot, sizeof(snapshot), 1, stdout);
    if (hrd_bytes)
        fwrite(vps->hdr, 1, hrd_bytes, stdout);
    fwrite(vps->data, 1, vps->data_size, stdout);
}

int main(void)
{
    uint32_t head[6];
    HEVCParamSets ps = {0};
    AVCodecContext *ctx = avcodec_alloc_context3(NULL);
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(diagnostic);
    while (fread(head, sizeof(head), 1, stdin) == 1) {
        unsigned mode = head[0], present = head[1], layers = head[2], seed = head[3];
        unsigned size = (head[5] + 7) / 8;
        size_t padding = AV_INPUT_BUFFER_PADDING_SIZE;
#if UNCHECKED_BITSTREAM_READER
        /* A declared two-HRD input can end inside a CPB. Give the uncapped
         * stock reader the zero-backed storage for the remaining syntax:
         * two HRDs, two CPB arrays per layer, four long Golombs and one flag. */
        padding += 2 * 2 * HEVC_MAX_SUB_LAYERS * HEVC_MAX_CPB_CNT * (4 * 64 + 1) / 8;
#endif
        uint8_t *data = av_mallocz(size + padding);
        GetBitContext gb;
        if (!data || fread(data, 1, size, stdin) != size || init_get_bits(&gb, data, head[5]) < 0)
            return 1;
        skip_bits_long(&gb, head[4]);
        if (mode == 1) {
            PTL ptl;
            memset(&ptl, seed & 8 ? 0xa5 : 0, sizeof(ptl));
            int ret = parse_ptl(&gb, ctx, present, &ptl, layers);
            observe(ret, &gb, sizeof(ptl));
            fwrite(&ptl, sizeof(ptl), 1, stdout);
        } else if (mode == 2) {
            HEVCHdrParams hrd;
            memset(&hrd, seed & 8 ? 0xa5 : 0, sizeof(hrd));
            hrd.nal_hrd_parameters_present_flag = seed & 1;
            hrd.vcl_hrd_parameters_present_flag = (seed >> 1) & 1;
            hrd.sub_pic_hrd_params_present_flag = (seed >> 2) & 1;
            for (unsigned i = 0; i < FF_ARRAY_ELEMS(hrd.cpb_cnt_minus1); ++i)
                hrd.cpb_cnt_minus1[i] = (i + seed) % 4;
            int ret = decode_hrd(&gb, present, &hrd, layers);
            observe(ret, &gb, sizeof(hrd));
            fwrite(&hrd, sizeof(hrd), 1, stdout);
        } else {
            check_vps(&gb, ctx, &ps, seed, present);
        }
        av_free(data);
        ++serial;
    }
    ff_hevc_ps_uninit(&ps);
    avcodec_free_context(&ctx);
    return ferror(stdin) || ferror(stdout);
}
