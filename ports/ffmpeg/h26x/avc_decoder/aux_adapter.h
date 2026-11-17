/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "aux_api.h"
#include "libavutil/intfloat.h"

bool vdca_sps(uint64_t owner, uint64_t *sps)
{
    *sps = (uintptr_t)((H264Context *)(uintptr_t)owner)->ps.sps;
    return true;
}
bool vdca_sps_reorder(uint64_t sps, uint64_t *count)
{
    *count = ((const SPS *)(uintptr_t)sps)->num_reorder_frames; return true;
}
int avpriv_h264_has_num_reorder_frames(AVCodecContext *avctx)
{
    uint64_t n;
    vive_avc_reorder_count((uintptr_t)avctx->priv_data, &n);
    return n;
}

typedef struct AVCConceal {
    const H264Context *h;
    H264SliceContext *sl;
    int (*motion)[2][4][2];
} AVCConceal;
static AVCConceal *vdca_er(uint64_t j) { return (AVCConceal *)(uintptr_t)j; }
bool vdca_er_position(uint64_t job, uint64_t x, uint64_t y, uint64_t index)
{
    H264SliceContext *sl = vdca_er(job)->sl;
    sl->mb_x = (int32_t)x; sl->mb_y = (int32_t)y; sl->mb_xy = (int32_t)index; return true;
}
bool vdca_er_ref(uint64_t job, uint64_t i, uint64_t *data, uint64_t *flags)
{
    H264Ref *ref = &vdca_er(job)->sl->ref_list[0][i];
    *data = (uintptr_t)ref->data[0]; *flags = ref->reference; return true;
}
bool vdca_er_notice(uint64_t job, uint64_t missing)
{
    av_log(vdca_er(job)->h->avctx, AV_LOG_DEBUG, "%s", missing ? "Reference invalid\n" :
           "Reference not available for error concealing\n");
    return true;
}
bool vdca_er_fill(uint64_t raw, uint64_t index, uint64_t ref)
{
    AVCConceal *j = vdca_er(raw);
    H264SliceContext *sl = j->sl;
    return vive_avc_er_cache((uint8_t *)&j->h->cur_pic.ref_index[0][4 * index], 4,
                             (uint8_t *)&sl->ref_cache[0][scan8[0]], 28,
                             (uint8_t *)&sl->mv_cache[0][scan8[0]], 28 * 4, ref,
                             (uint32_t)(*j->motion)[0][0][0], (uint32_t)(*j->motion)[0][0][1],
                             HAVE_BIGENDIAN);
}
bool vdca_er_frame_mode(uint64_t job, uint64_t mbaff, uint64_t field)
{
    H264SliceContext *sl = vdca_er(job)->sl;
    sl->mb_mbaff = mbaff; sl->mb_field_decoding_flag = field; return true;
}
bool vdca_er_decode(uint64_t job)
{
    AVCConceal *j = vdca_er(job);
    ff_h264_hl_decode_mb(j->h, j->sl); return true;
}
static void h264_er_decode_mb(void *opaque, int ref, int mv_dir, int mv_type, int (*mv)[2][4][2],
                              int x, int y, int intra, int skipped)
{
    const H264Context *h = opaque;
    H264SliceContext *sl = &h->slice_ctx[0];
    AVCConceal j = { h, sl, mv };
    vive_avc_er_macroblock(sl->non_zero_count_cache, sizeof(sl->non_zero_count_cache),
                           (uintptr_t)&j, (uint32_t)x, (uint32_t)y, h->mb_stride, (uint32_t)ref, sl->ref_count[0]);
}

bool vdca_band_layout(uint64_t owner, uint64_t *chroma, uint64_t *pitch, uint64_t *uvpitch)
{
    const H264Context *h = (const H264Context *)(uintptr_t)owner;
    *chroma = av_pix_fmt_desc_get(h->avctx->pix_fmt)->log2_chroma_h;
    *pitch = (uint32_t)h->cur_pic.f->linesize[0]; *uvpitch = (uint32_t)h->cur_pic.f->linesize[1];
    return true;
}
bool vdca_band_call(uint64_t raw, uint64_t y, uint64_t height, uint64_t luma, uint64_t chroma)
{
    const H264Context *h = (const H264Context *)(uintptr_t)raw;
    int offsets[AV_NUM_DATA_POINTERS] = { (int32_t)luma, (int32_t)chroma, (int32_t)chroma };
    emms_c();
    h->avctx->draw_horiz_band(h->avctx, h->cur_pic.f, offsets, (int32_t)y, h->picture_structure, (int32_t)height);
    return true;
}
void ff_h264_draw_horiz_band(const H264Context *h, H264SliceContext *sl, int y, int height)
{
    AVCodecContext *av = h->avctx;
    vive_avc_draw_band((uintptr_t)h, av->draw_horiz_band != NULL, h->picture_structure != PICT_FRAME,
                       h->first_field, av->slice_flags & SLICE_FLAG_ALLOW_FIELD, (uint32_t)y,
                       (uint32_t)height, (uint32_t)av->height);
}

typedef struct AVCGreen { const H264SEIGreenMetaData *g; void *logctx; } AVCGreen;
static AVCGreen *vdca_green(uint64_t j) { return (AVCGreen *)(uintptr_t)j; }
bool vdca_green_line(uint64_t raw, uint64_t code, uint64_t value)
{
    void *ctx = vdca_green(raw)->logctx;
    static const char *const fields[] = { "green_metadata_type", "green_metadata_period_type",
        "green_metadata_num_seconds", "green_metadata_num_pictures", "xsd_metric_type" };
    if (!code)
        av_log(ctx, AV_LOG_DEBUG, "Green Metadata Info SEI message\n");
    if (code == 5)
        av_log(ctx, AV_LOG_DEBUG, "  xsd_metric_value: %f\n", av_int2float((uint32_t)value));
    else
        av_log(ctx, AV_LOG_DEBUG, "  %s: %d\n", fields[code], (int)value);
    return true;
}
bool vdca_metric_fields(uint64_t raw, uint64_t *a, uint64_t *b, uint64_t *c, uint64_t *d)
{
    const H264SEIGreenMetaData *g = vdca_green(raw)->g;
    *a = g->percent_non_zero_macroblocks; *b = g->percent_intra_coded_macroblocks;
    *c = g->percent_six_tap_filtering; *d = g->percent_alpha_point_deblocking_instance;
    return true;
}
bool vdca_green_metrics(uint64_t raw, uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    av_log(vdca_green(raw)->logctx, AV_LOG_DEBUG, "  SEI GREEN Complexity Metrics: %f %f %f %f\n",
           av_int2float(a), av_int2float(b), av_int2float(c), av_int2float(d));
    return true;
}
static void debug_green_metadata(const H264SEIGreenMetaData *g, void *logctx)
{
    AVCGreen j = { g, logctx };
    vive_avc_green_metadata((uintptr_t)&j, g->green_metadata_type, g->period_type, g->num_seconds,
                            g->num_pictures, g->xsd_metric_type, g->xsd_metric_value);
}
