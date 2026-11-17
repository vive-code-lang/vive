/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The AVC and HEVC headers supply their actual typed CBS fields. */
#define META_SPS(h) ((RawSPS *)(uintptr_t)(h))
#define META_CTX(h) ((MetadataContext *)metadata_job(h)->bsf->priv_data)

bool META(ratios)(uint64_t h, uint64_t *sn, uint64_t *sd, uint64_t *tn, uint64_t *td)
{
    const MetadataContext *ctx = META_CTX(h);
    *sn = ctx->sample_aspect_ratio.num;
    *sd = ctx->sample_aspect_ratio.den;
    *tn = ctx->tick_rate.num;
    *td = ctx->tick_rate.den;
    return true;
}

bool META(aspect)(uint64_t h, uint64_t idc)
{
    META_SPS(h)->vui.aspect_ratio_idc = idc;
    META_SPS(h)->vui.aspect_ratio_info_present_flag = 1;
    return true;
}

bool META(sar)(uint64_t h, uint64_t width, uint64_t height)
{
    META_SPS(h)->vui.sar_width = width;
    META_SPS(h)->vui.sar_height = height;
    return true;
}

bool META(colour_options)(uint64_t h, uint64_t *format, uint64_t *full,
                          uint64_t *primaries, uint64_t *transfer, uint64_t *matrix)
{
    const MetadataContext *ctx = META_CTX(h);
    *format = ctx->video_format;
    *full = ctx->video_full_range_flag;
    *primaries = ctx->colour_primaries;
    *transfer = ctx->transfer_characteristics;
    *matrix = ctx->matrix_coefficients;
    return true;
}

bool META(colour_values)(uint64_t h, uint64_t *signal, uint64_t *description,
                         uint64_t *format, uint64_t *full, uint64_t *primaries,
                         uint64_t *transfer, uint64_t *matrix)
{
    const RawSPS *sps = META_SPS(h);
    *signal = sps->vui.video_signal_type_present_flag;
    *description = sps->vui.colour_description_present_flag;
    *format = sps->vui.video_format;
    *full = sps->vui.video_full_range_flag;
    *primaries = sps->vui.colour_primaries;
    *transfer = sps->vui.transfer_characteristics;
    *matrix = sps->vui.matrix_coefficients;
    return true;
}

bool META(put_colour)(uint64_t h, uint64_t description, uint64_t format,
                      uint64_t full, uint64_t primaries, uint64_t transfer, uint64_t matrix)
{
    RawSPS *sps = META_SPS(h);
    sps->vui.video_signal_type_present_flag = 1;
    sps->vui.colour_description_present_flag = description;
    sps->vui.video_format = format;
    sps->vui.video_full_range_flag = full;
    sps->vui.colour_primaries = primaries;
    sps->vui.transfer_characteristics = transfer;
    sps->vui.matrix_coefficients = matrix;
    return true;
}

bool META(chroma_option)(uint64_t h, uint64_t *loc)
{
    *loc = META_CTX(h)->chroma_sample_loc_type;
    return true;
}

bool META(put_chroma)(uint64_t h, uint64_t loc)
{
    RawSPS *sps = META_SPS(h);
    sps->vui.chroma_sample_loc_type_top_field = loc;
    sps->vui.chroma_sample_loc_type_bottom_field = loc;
    sps->vui.chroma_loc_info_present_flag = 1;
    return true;
}

bool META(put_time)(uint64_t h, uint64_t num, uint64_t den)
{
    RawSPS *sps = META_SPS(h);
    sps->vui.TIME_FIELD(time_scale) = num;
    sps->vui.TIME_FIELD(num_units_in_tick) = den;
    sps->vui.TIME_FIELD(timing_info_present_flag) = 1;
    return true;
}

bool META(crop_options)(uint64_t h, uint64_t *left, uint64_t *right,
                        uint64_t *top, uint64_t *bottom)
{
    const MetadataContext *ctx = META_CTX(h);
    *left = ctx->crop_left;
    *right = ctx->crop_right;
    *top = ctx->crop_top;
    *bottom = ctx->crop_bottom;
    return true;
}

bool META(crop_geometry)(uint64_t h, uint64_t *separate, uint64_t *chroma, uint64_t *frame)
{
    const RawSPS *sps = META_SPS(h);
    *separate = sps->separate_colour_plane_flag;
    *chroma = sps->chroma_format_idc;
    *frame = FRAME_ONLY(sps);
    return true;
}

bool META(bad_crop)(uint64_t h, uint64_t side, uint64_t unit)
{
    static const char *const names[] = { "left", "right", "top", "bottom" };
    MetadataJob *job = metadata_job(h);
    av_log(job->bsf, AV_LOG_ERROR, "Invalid value for crop_%s: must be a multiple of %d.\n",
           names[side], (int)unit);
    return metadata_result(job, AVERROR(EINVAL));
}

bool META(put_crop)(uint64_t h, uint64_t side, uint64_t offset)
{
    RawSPS *sps = META_SPS(h);
    switch (side) {
    case 0: sps->CROP_FIELD(left)   = offset; break;
    case 1: sps->CROP_FIELD(right)  = offset; break;
    case 2: sps->CROP_FIELD(top)    = offset; break;
    case 3: sps->CROP_FIELD(bottom) = offset; break;
    }
    sps->CROP_FLAG = 1;
    return true;
}

bool META(enable_vui)(uint64_t h)
{
    META_SPS(h)->vui_parameters_present_flag = 1;
    return true;
}

bool META(content)(uint64_t h, uint64_t i, uint64_t *p)
{
    *p = (uintptr_t)metadata_job(h)->fragment->units[i].content;
    return true;
}
