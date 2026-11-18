/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/hevc/ps.c"
#include "libavutil/intreadwrite.h"

static HEVCVPS *fixture_vps(unsigned layers)
{
    HEVCVPS *vps = av_refstruct_allocz(sizeof(*vps));
    vps->vps_max_sub_layers = HEVC_MAX_SUB_LAYERS;
    vps->nb_layers = layers;
    vps->rep_format = (RepFormat){ .pic_width_in_luma_samples = 64, .pic_height_in_luma_samples = 48,
                                   .chroma_format_idc = 1, .bit_depth_luma = 10, .bit_depth_chroma = 10 };
    vps->dpb_size.max_dec_pic_buffering = 4;
    vps->dpb_size.max_num_reorder_pics = 2;
    return vps;
}

static int syntax_case(uint8_t *bytes, int bits, uint8_t *header, AVCodecContext *avctx, HEVCSPS *sps)
{
    const HEVCVPS *slots[HEVC_MAX_VPS_COUNT] = { NULL };
    HEVCVPS *vps = fixture_vps(header[1] & 128 ? 1 : 2);
    unsigned id = UINT_MAX;
    GetBitContext gb;
    int flags = header[0], layer = header[1] & 63;
    if (flags & 2)
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(slots); i++)
            slots[i] = vps;
    if (init_get_bits(&gb, bytes, bits) < 0)
        return -1;
    skip_bits_long(&gb, header[3]);
    avctx->flags2 = flags & 4 ? AV_CODEC_FLAG2_IGNORE_CROP : 0;
    avctx->err_recognition = flags & 8 ? AV_EF_EXPLODE : 0;
    memset(sps, 0, sizeof(*sps));
    int ret = ff_hevc_parse_sps(sps, &gb, &id, layer, flags & 16, flags & 1 ? slots : NULL, avctx);
    uint32_t result[] = { ret, get_bits_count(&gb), id, !!sps->vps };
    av_refstruct_unref(&sps->vps);
    av_refstruct_unref(&vps);
    return fwrite(result, sizeof(result), 1, stdout) && fwrite(sps, sizeof(*sps), 1, stdout) ? 0 : -1;
}

static int lifecycle(uint8_t *bytes, int bits, AVCodecContext *avctx)
{
    HEVCParamSets ps = { 0 };
    GetBitContext gb;
    uint32_t result[23] = { 0 };
    ps.vps_list[0] = fixture_vps(2);
    init_get_bits(&gb, bytes, bits);
    result[0] = ff_hevc_decode_nal_sps(&gb, avctx, &ps, 0, 0);
    if (!ps.sps_list[0])
        return -1;
    const HEVCSPS *original = av_refstruct_ref_c(ps.sps_list[0]);
    HEVCPPS *related = av_refstruct_allocz(sizeof(*related));
    HEVCPPS *other = av_refstruct_allocz(sizeof(*other));
    other->sps_id = 1;
    ps.pps_list[0] = related;
    ps.pps_list[1] = other;
    init_get_bits(&gb, bytes, bits);
    result[1] = ff_hevc_decode_nal_sps(&gb, avctx, &ps, 0, 0);
    result[2] = original == ps.sps_list[0];
    result[3] = related == ps.pps_list[0];
    init_get_bits(&gb, bytes, 1);
    result[4] = ff_hevc_decode_nal_sps(&gb, avctx, &ps, 0, 0);
    result[5] = original == ps.sps_list[0];
    result[6] = related == ps.pps_list[0];
    init_get_bits(&gb, bytes, bits);
    av_max_alloc(1);
    result[7] = ff_hevc_decode_nal_sps(&gb, avctx, &ps, 0, 0);
    av_max_alloc(SIZE_MAX);
    result[8] = original == ps.sps_list[0];
    result[9] = related == ps.pps_list[0];
    /* Changing only the trailing stop bit changes the stored bytes without
     * affecting any decoded fields or the allocation length. */
    unsigned last = bits - 1;
    bytes[last >> 3] ^= 1U << (7 - (last & 7));
    init_get_bits(&gb, bytes, bits);
    result[18] = ff_hevc_decode_nal_sps(&gb, avctx, &ps, 0, 0);
    result[19] = original == ps.sps_list[0];
    result[20] = !ps.pps_list[0];
    result[21] = other == ps.pps_list[1];
    bytes[last >> 3] ^= 1U << (7 - (last & 7));
    ps.pps_list[0] = av_refstruct_allocz(sizeof(*related));
    /* The same syntax with an extra trailing octet is a distinct stored SPS. */
    init_get_bits(&gb, bytes, bits + 8);
    result[10] = ff_hevc_decode_nal_sps(&gb, avctx, &ps, 0, 0);
    result[11] = original == ps.sps_list[0];
    result[12] = !ps.pps_list[0];
    result[13] = other == ps.pps_list[1];
    ps.pps_list[0] = av_refstruct_allocz(sizeof(*related));
    remove_vps(&ps, 0);
    result[14] = !ps.vps_list[0];
    result[15] = !ps.sps_list[0];
    result[16] = !ps.pps_list[0];
    result[17] = other == ps.pps_list[1];
    av_refstruct_unref(&original);
    ps.vps_list[1] = fixture_vps(1);
    ps.sps_list[2] = av_refstruct_allocz(sizeof(*ps.sps_list[2]));
    ff_hevc_ps_uninit(&ps);
    result[22] = !ps.vps_list[1] && !ps.sps_list[2] && !ps.pps_list[1];
    return fwrite(result, sizeof(result), 1, stdout) ? 0 : -1;
}

int main(int argc, char **argv)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV444P, AV_PIX_FMT_YUV444P10,
        AV_PIX_FMT_YUV444P12, AV_PIX_FMT_YUV422P, AV_PIX_FMT_GRAY8,
    };
    HEVCSPS *sps = av_mallocz(sizeof(*sps));
    AVCodecContext *avctx = avcodec_alloc_context3(NULL);
    uint8_t header[6];
    av_log_set_level(AV_LOG_QUIET);
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned bits = AV_RB16(header + 4);
        size_t size = (bits + 7) / 8;
        uint8_t *bytes = av_mallocz(size + 1 + AV_INPUT_BUFFER_PADDING_SIZE);
        GetBitContext gb;
        if (fread(bytes, 1, size, stdin) != size || init_get_bits(&gb, bytes, bits) < 0)
            return 2;
        if (argc > 1) {
            int ret = !strcmp(argv[1], "syntax") ? syntax_case(bytes, bits, header, avctx, sps)
                                                 : lifecycle(bytes, bits, avctx);
            av_free(bytes);
            if (ret < 0)
                return 4;
            continue;
        }
        memset(&sps->vui, 0x25, sizeof(sps->vui));
        memset(&sps->hdr, 0, sizeof(sps->hdr));
        sps->max_sub_layers = 1;
        sps->chroma_format_idc = header[0];
        sps->pix_fmt = formats[header[1]];
        avctx->flags2 = header[2] & 1 ? AV_CODEC_FLAG2_IGNORE_CROP : 0;
        skip_bits_long(&gb, header[3]);
        decode_vui(&gb, avctx, header[2] & 2, sps);
        uint32_t result[] = { get_bits_count(&gb), sps->pix_fmt };
        if (!fwrite(result, sizeof(result), 1, stdout) ||
            !fwrite(&sps->vui, sizeof(sps->vui), 1, stdout) ||
            !fwrite(&sps->hdr, sizeof(sps->hdr), 1, stdout))
            return 3;
        av_free(bytes);
    }
    avcodec_free_context(&avctx);
    av_free(sps);
    return ferror(stdin) || fflush(stdout) != 0;
}
