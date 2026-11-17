/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <metadata_cbs.h>

METADATA_UNIT(ff_vive_m2_md_unit)

bool ff_vive_m2_md_extension(uint64_t content, uint64_t *kind)
{
    MPEG2RawExtensionData *ext = (void *)(uintptr_t)content;
    *kind = ext->extension_start_code_identifier;
    return true;
}

bool ff_vive_m2_md_warning(uint64_t bsf)
{
    av_log((void *)(uintptr_t)bsf, AV_LOG_WARNING,
           "Stream contains a sequence header but not a sequence extension: maybe it's actually MPEG-1?\n");
    return true;
}

bool ff_vive_m2_md_reduce_aspect(uint64_t bsf, uint64_t *n, uint64_t *d)
{
    MPEG2MetadataContext *ctx = ((AVBSFContext *)(uintptr_t)bsf)->priv_data;
    AVRational aspect = ctx->display_aspect_ratio;
    int num, den;
    av_reduce(&num, &den, aspect.num, aspect.den, 65535);
    *n = num;
    *d = den;
    return true;
}

bool ff_vive_m2_md_aspect(uint64_t header, uint64_t code)
{
    MPEG2RawSequenceHeader *sh = (void *)(uintptr_t)header;
    sh->aspect_ratio_information = code;
    return true;
}

bool ff_vive_m2_md_closest_rate(uint64_t bsf, uint64_t *base, uint64_t *n, uint64_t *d)
{
    MPEG2MetadataContext *ctx = ((AVBSFContext *)(uintptr_t)bsf)->priv_data;
    int code, num, den;
    ff_mpeg12_find_best_frame_rate(ctx->frame_rate, &code, &num, &den, 0);
    *base = code;
    *n = num;
    *d = den;
    return true;
}

bool ff_vive_m2_md_rate(uint64_t header, uint64_t extension, uint64_t code, uint64_t n, uint64_t d)
{
    MPEG2RawSequenceHeader *sh = (void *)(uintptr_t)header;
    MPEG2RawExtensionData *ext = (void *)(uintptr_t)extension;
    sh->frame_rate_code = code;
    ext->data.sequence.frame_rate_extension_n = n;
    ext->data.sequence.frame_rate_extension_d = d;
    return true;
}

bool ff_vive_m2_md_dimensions(uint64_t header, uint64_t extension, uint64_t *width,
                              uint64_t *height, uint64_t *high_width, uint64_t *high_height)
{
    MPEG2RawSequenceHeader *sh = (void *)(uintptr_t)header;
    MPEG2RawExtensionData *ext = (void *)(uintptr_t)extension;
    *width = sh->horizontal_size_value;
    *height = sh->vertical_size_value;
    *high_width = ext->data.sequence.horizontal_size_extension;
    *high_height = ext->data.sequence.vertical_size_extension;
    return true;
}

bool ff_vive_m2_md_insert(uint64_t ref, uint64_t index, uint64_t width, uint64_t height,
                          uint64_t *content)
{
    MetadataInsert *job = (void *)(uintptr_t)ref;
    MPEG2MetadataContext *ctx = job->bsf->priv_data;
    MPEG2RawExtensionData *ext = &ctx->sequence_display_extension;
    *ext = (MPEG2RawExtensionData) {
        .extension_start_code = MPEG2_START_EXTENSION,
        .extension_start_code_identifier = MPEG2_EXTENSION_SEQUENCE_DISPLAY,
        .data.sequence_display = { .display_horizontal_size = width, .display_vertical_size = height },
    };
    job->error = ff_cbs_insert_unit_content(job->frag, index, MPEG2_START_EXTENSION, ext, NULL);
    if (job->error < 0) {
        av_log(job->bsf, AV_LOG_ERROR, "Failed to insert new sequence display extension.\n");
        return false;
    }
    *content = (uintptr_t)ext;
    return true;
}

bool ff_vive_m2_md_read_display(uint64_t content, uint64_t *video, uint64_t *described,
                                uint64_t *primaries, uint64_t *transfer, uint64_t *matrix)
{
    MPEG2RawExtensionData *ext = (void *)(uintptr_t)content;
    MPEG2RawSequenceDisplayExtension *s = &ext->data.sequence_display;
    *video = s->video_format;
    *described = s->colour_description;
    *primaries = s->colour_primaries;
    *transfer = s->transfer_characteristics;
    *matrix = s->matrix_coefficients;
    return true;
}

bool ff_vive_m2_md_write_display(uint64_t content, uint64_t video, uint64_t described,
                                 uint64_t primaries, uint64_t transfer, uint64_t matrix)
{
    MPEG2RawExtensionData *ext = (void *)(uintptr_t)content;
    MPEG2RawSequenceDisplayExtension *s = &ext->data.sequence_display;
    s->video_format = video;
    s->colour_description = described;
    s->colour_primaries = primaries;
    s->transfer_characteristics = transfer;
    s->matrix_coefficients = matrix;
    return true;
}

static int mpeg2_metadata_update_fragment(AVBSFContext *bsf, AVPacket *pkt,
                                          CodedBitstreamFragment *frag)
{
    MPEG2MetadataContext *ctx = bsf->priv_data;
    MetadataInsert job = { bsf, frag, AVERROR_INVALIDDATA };
    uint64_t warned;
    if (!vive_mpeg2_metadata((uintptr_t)&job, (uintptr_t)bsf, (uintptr_t)frag, frag->nb_units,
                             ctx->display_aspect_ratio.num && ctx->display_aspect_ratio.den,
                             ctx->frame_rate.num && ctx->frame_rate.den, ctx->video_format,
                             ctx->colour_primaries, ctx->transfer_characteristics,
                             ctx->matrix_coefficients, ctx->mpeg1_warned, &warned))
        return job.error;
    ctx->mpeg1_warned = warned;
    return 0;
}

static int mpeg2_metadata_check_options(AVBSFContext *bsf)
{
    static const char *const names[] = { NULL, "colour_primaries", "transfer_characteristics",
                                         "matrix_coefficients" };
    MPEG2MetadataContext *ctx = bsf->priv_data;
    uint64_t invalid;
    if (!vive_mpeg2_metadata_invalid(ctx->colour_primaries, ctx->transfer_characteristics,
                                     ctx->matrix_coefficients, &invalid))
        return AVERROR_INVALIDDATA;
    if (invalid) {
        av_log(bsf, AV_LOG_ERROR, "The value 0 for %s is forbidden.\n", names[invalid]);
        return AVERROR(EINVAL);
    }
    return 0;
}
