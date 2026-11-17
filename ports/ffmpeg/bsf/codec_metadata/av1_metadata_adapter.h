/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <metadata_cbs.h>

METADATA_UNIT(ff_vive_av1_md_unit)

static AV1RawSequenceHeader *md_sequence(uint64_t content)
{
    AV1RawOBU *obu = (void *)(uintptr_t)content;
    return &obu->obu.sequence_header;
}

bool ff_vive_av1_md_read(uint64_t content, uint64_t *primaries, uint64_t *transfer, uint64_t *matrix,
                         uint64_t *mono, uint64_t *sub_x, uint64_t *sub_y)
{
    AV1RawColorConfig *color = &md_sequence(content)->color_config;
    *primaries = color->color_primaries;
    *transfer = color->transfer_characteristics;
    *matrix = color->matrix_coefficients;
    *mono = color->mono_chrome;
    *sub_x = color->subsampling_x;
    *sub_y = color->subsampling_y;
    return true;
}

bool ff_vive_av1_md_color(uint64_t content, uint64_t primaries, uint64_t transfer, uint64_t matrix)
{
    AV1RawColorConfig *color = &md_sequence(content)->color_config;
    color->color_description_present_flag = 1;
    color->color_primaries = primaries;
    color->transfer_characteristics = transfer;
    color->matrix_coefficients = matrix;
    return true;
}

bool ff_vive_av1_md_range(uint64_t content, uint64_t range)
{
    md_sequence(content)->color_config.color_range = range;
    return true;
}

bool ff_vive_av1_md_chroma(uint64_t content, uint64_t position)
{
    md_sequence(content)->color_config.chroma_sample_position = position;
    return true;
}

bool ff_vive_av1_md_warning(uint64_t bsf, uint64_t kind)
{
    av_log((void *)(uintptr_t)bsf, AV_LOG_WARNING, "%s",
           kind ? "Warning: chroma_sample_position can only be set for 4:2:0 streams.\n" :
                  "Warning: color_range cannot be set on RGB streams encoded in BT.709 sRGB.\n");
    return true;
}

bool ff_vive_av1_md_reduce_ticks(uint64_t bsf, uint64_t *n, uint64_t *d)
{
    AV1MetadataContext *ctx = ((AVBSFContext *)(uintptr_t)bsf)->priv_data;
    AVRational tick = ctx->tick_rate;
    int num, den;
    av_reduce(&num, &den, tick.num, tick.den, UINT32_MAX);
    *n = num;
    *d = den;
    return true;
}

bool ff_vive_av1_md_time(uint64_t content, uint64_t scale, uint64_t units)
{
    AV1RawSequenceHeader *seq = md_sequence(content);
    seq->timing_info.time_scale = scale;
    seq->timing_info.num_units_in_display_tick = units;
    seq->timing_info_present_flag = 1;
    return true;
}

bool ff_vive_av1_md_interval(uint64_t content, uint64_t minus_one)
{
    AV1RawTimingInfo *tim = &md_sequence(content)->timing_info;
    tim->equal_picture_interval = 1;
    tim->num_ticks_per_picture_minus_1 = minus_one;
    return true;
}

bool ff_vive_av1_md_insert(uint64_t ref)
{
    MetadataInsert *job = (void *)(uintptr_t)ref;
    AV1MetadataContext *ctx = job->bsf->priv_data;
    job->error = ff_cbs_insert_unit_content(job->frag, 0, AV1_OBU_TEMPORAL_DELIMITER,
                                            &ctx->td_obu, NULL);
    if (job->error < 0)
        av_log(job->bsf, AV_LOG_ERROR, "Failed to insert Temporal Delimiter.\n");
    return job->error >= 0;
}

bool ff_vive_av1_md_delete(uint64_t fragment, uint64_t index)
{
    ff_cbs_delete_unit((void *)(uintptr_t)fragment, index);
    return true;
}

static int av1_metadata_update_fragment(AVBSFContext *bsf, AVPacket *pkt,
                                        CodedBitstreamFragment *frag)
{
    AV1MetadataContext *ctx = bsf->priv_data;
    MetadataInsert job = { bsf, frag, AVERROR_INVALIDDATA };
    if (!vive_av1_metadata((uintptr_t)&job, (uintptr_t)bsf, (uintptr_t)frag, frag->nb_units,
                           pkt != NULL, ctx->td, ctx->delete_padding, ctx->color_primaries,
                           ctx->transfer_characteristics, ctx->matrix_coefficients, ctx->color_range,
                           ctx->chroma_sample_position, ctx->tick_rate.num && ctx->tick_rate.den,
                           ctx->num_ticks_per_picture))
        return job.error;
    return 0;
}
