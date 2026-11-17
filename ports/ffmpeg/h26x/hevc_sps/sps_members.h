/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* These bindings preserve each field's native C type and width. */
#define SPS_PUT(name) \
    bool ff_vive_sps_put_##name(uint64_t job, uint64_t value) \
    { sps_job(job)->sps->name = value; return true; }
#define SPS_GET(name) \
    bool ff_vive_sps_get_##name(uint64_t job, uint64_t *value) \
    { *value = (uint32_t)sps_job(job)->sps->name; return true; }

#include "sps_fields.inc"
#undef SPS_GET
#undef SPS_PUT

bool ff_vive_sps_notice(uint64_t job, uint64_t pos, uint64_t event, uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    AVCodecContext *avctx = sps_job(job)->avctx;
    ff_vive_h26x_at(sps_job(job)->gb, pos);
    switch (event) {
    case 0:
        av_log(avctx, AV_LOG_ERROR, "VPS %d does not exist\n", (int)a);
        break;
    case 1:
        av_log(avctx, AV_LOG_ERROR, "sps_max_sub_layers out of range: %d\n", (int)a);
        break;
    case 2:
        av_log(avctx, AV_LOG_ERROR, "SPS id out of range: %d\n", (int)a);
        break;
    case 3:
        av_log(avctx, AV_LOG_WARNING, "SPS %d references an unsupported VPS extension. Ignoring\n", (int)a);
        break;
    case 4:
        av_log(avctx, AV_LOG_ERROR, "sps_rep_format_idx!=0\n");
        break;
    case 5:
        av_log(avctx, AV_LOG_ERROR, "chroma_format_idc %d is invalid\n", (int)a);
        break;
    case 6:
        av_log(avctx, AV_LOG_DEBUG, "discarding sps conformance window, original values are l:%u r:%u t:%u b:%u\n", (unsigned)a, (unsigned)b, (unsigned)c, (unsigned)d);
        break;
    case 7:
        av_log(avctx, AV_LOG_ERROR, "Luma bit depth (%d) is out of range\n", (int)a);
        break;
    case 8:
        av_log(avctx, AV_LOG_ERROR, "Chroma bit depth (%d) is out of range\n", (int)a);
        break;
    case 9:
        av_log(avctx, AV_LOG_ERROR, "Luma bit depth (%d) is different from chroma bit depth (%d), this is unsupported.\n", (int)a, (int)b);
        break;
    case 10:
        av_log(avctx, AV_LOG_ERROR, "log2_max_pic_order_cnt_lsb_minus4 out range: %d\n", (int)a);
        break;
    case 11:
        av_log(avctx, AV_LOG_ERROR, "sps_max_dec_pic_buffering_minus1 out of range: %d\n", (int)a);
        break;
    case 12:
        av_log(avctx, AV_LOG_WARNING, "sps_max_num_reorder_pics out of range: %d\n", (int)a);
        break;
    case 13:
        av_log(avctx, AV_LOG_ERROR, "Invalid value %d for log2_min_cb_size", (int)a);
        break;
    case 14:
        av_log(avctx, AV_LOG_ERROR, "Invalid value %d for log2_diff_max_min_coding_block_size", (int)a);
        break;
    case 15:
        av_log(avctx, AV_LOG_ERROR, "Invalid value for log2_min_tb_size");
        break;
    case 16:
        av_log(avctx, AV_LOG_ERROR, "Invalid value %d for log2_diff_max_min_transform_block_size", (int)a);
        break;
    case 17:
        av_log(avctx, AV_LOG_ERROR, "sps_infer_scaling_list_flag=1 not supported\n");
        break;
    case 18:
        av_log(avctx, AV_LOG_ERROR, "PCM bit depth (%d, %d) is greater than normal bit depth (%d)\n", (int)a, (int)b, (int)c);
        break;
    case 19:
        av_log(avctx, AV_LOG_ERROR, "Too many short term RPS: %d.\n", (int)a);
        break;
    case 20:
        av_log(avctx, AV_LOG_ERROR, "Too many long term ref pics: %d.\n", (int)a);
        break;
    case 21:
        av_log(avctx, AV_LOG_WARNING, "extended_precision_processing_flag not yet implemented\n");
        break;
    case 22:
        av_log(avctx, AV_LOG_WARNING, "high_precision_offsets_enabled_flag not yet implemented\n");
        break;
    case 23:
        av_log(avctx, AV_LOG_WARNING, "cabac_bypass_alignment_enabled_flag not yet implemented\n");
        break;
    case 24:
        av_log(avctx, AV_LOG_WARNING, "sps_3d_extension_flag not yet implemented\n");
        break;
    case 25:
        av_log(avctx, AV_LOG_ERROR, "sps_num_palette_predictor_initializers out of range: %u\n", (unsigned)a);
        break;
    case 26:
        av_log(avctx, AV_LOG_WARNING, "Invalid cropping offsets: %u/%u/%u/%u\n", (unsigned)a, (unsigned)b, (unsigned)c, (unsigned)d);
        break;
    case 27:
        av_log(avctx, AV_LOG_WARNING, "Displaying the whole video surface.\n");
        break;
    case 28:
        av_log(avctx, AV_LOG_ERROR, "CTB size out of range: 2^%d\n", (int)a);
        break;
    case 29:
        av_log(avctx, AV_LOG_ERROR, "log2_ctb_size %d differs from the bounds of any known profile\n", (int)a);
        avpriv_request_sample(avctx, "log2_ctb_size %d", (int)a);
        break;
    case 30:
        av_log(avctx, AV_LOG_ERROR, "Invalid coded frame dimensions.\n");
        break;
    case 31:
        av_log(avctx, AV_LOG_ERROR, "max_transform_hierarchy_depth_inter out of range: %d\n", (int)a);
        break;
    case 32:
        av_log(avctx, AV_LOG_ERROR, "max_transform_hierarchy_depth_intra out of range: %d\n", (int)a);
        break;
    case 33:
        av_log(avctx, AV_LOG_ERROR, "max transform block size out of range: %d\n", (int)a);
        break;
    case 34:
        av_log(avctx, AV_LOG_ERROR, "Overread SPS by %d bits\n", (int)a);
        break;
    }
    return true;
}
