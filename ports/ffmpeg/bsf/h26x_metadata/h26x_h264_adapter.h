/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include <h26x_metadata_job.h>

typedef H264RawSPS RawSPS;
typedef H264MetadataContext MetadataContext;
#define META(name) ff_meta_h264_##name
#define TIME_FIELD(field) field
#define FRAME_ONLY(sps) ((sps)->frame_mbs_only_flag)
#define CROP_FIELD(side) frame_crop_##side##_offset
#define CROP_FLAG frame_cropping_flag
#include <h26x_sps_adapter.h>

META_BASE(h264)

bool META(count)(uint64_t h, uint64_t *n)
{
    *n = metadata_job(h)->fragment->nb_units;
    return true;
}

bool META(slice)(uint64_t h, uint64_t i, uint64_t *type)
{
    const H264RawSlice *slice = metadata_job(h)->fragment->units[i].content;
    *type = slice->header.slice_type;
    return true;
}

bool META(insert)(uint64_t h, uint64_t type)
{
    MetadataJob *job = metadata_job(h);
    MetadataContext *ctx = META_CTX(h);
    ctx->aud_nal = (H264RawAUD) { .nal_unit_header.nal_unit_type = H264_NAL_AUD,
                                  .primary_pic_type = type };
    int ret = ff_cbs_insert_unit_content(job->fragment, 0, H264_NAL_AUD, &ctx->aud_nal, NULL);
    if (ret < 0)
        av_log(job->bsf, AV_LOG_ERROR, "Failed to insert AUD.\n");
    return metadata_result(job, ret);
}

bool META(bad_aud)(uint64_t h)
{
    av_log(metadata_job(h)->bsf, AV_LOG_ERROR,
           "No usable primary_pic_type: invalid slice types?\n");
    return false;
}

bool META(avc_options)(uint64_t h, uint64_t *overscan, uint64_t *fixed, uint64_t *clear)
{
    const MetadataContext *ctx = META_CTX(h);
    *overscan = ctx->overscan_appropriate_flag;
    *fixed = ctx->fixed_frame_rate_flag;
    *clear = ctx->zero_new_constraint_set_flags;
    return true;
}

bool META(overscan)(uint64_t h, uint64_t value)
{
    META_SPS(h)->vui.overscan_appropriate_flag = value;
    META_SPS(h)->vui.overscan_info_present_flag = 1;
    return true;
}

bool META(fixed)(uint64_t h, uint64_t value)
{
    META_SPS(h)->vui.fixed_frame_rate_flag = value;
    return true;
}

bool META(clear_constraints)(uint64_t h)
{
    META_SPS(h)->constraint_set4_flag = 0;
    META_SPS(h)->constraint_set5_flag = 0;
    return true;
}

bool META(hrd)(uint64_t h, uint64_t *nal, uint64_t *vcl, uint64_t *nr,
               uint64_t *vr, uint64_t *ns, uint64_t *vs)
{
    const RawSPS *sps = META_SPS(h);
    *nal = sps->vui.nal_hrd_parameters_present_flag;
    *vcl = sps->vui.vcl_hrd_parameters_present_flag;
    *nr = sps->vui.nal_hrd_parameters.bit_rate_value_minus1[0];
    *vr = sps->vui.vcl_hrd_parameters.bit_rate_value_minus1[0];
    *ns = sps->vui.nal_hrd_parameters.bit_rate_scale;
    *vs = sps->vui.vcl_hrd_parameters.bit_rate_scale;
    return true;
}

bool META(layout)(uint64_t h, uint64_t *profile, uint64_t *width, uint64_t *height,
                  uint64_t *frame, uint64_t *restricted, uint64_t *dpb)
{
    const RawSPS *sps = META_SPS(h);
    *profile = sps->profile_idc;
    *width = sps->pic_width_in_mbs_minus1;
    *height = sps->pic_height_in_map_units_minus1;
    *frame = sps->frame_mbs_only_flag;
    *restricted = sps->vui.bitstream_restriction_flag;
    *dpb = sps->vui.max_dec_frame_buffering;
    return true;
}

bool META(time)(uint64_t h, uint64_t *present, uint64_t *scale, uint64_t *tick)
{
    const RawSPS *sps = META_SPS(h);
    *present = sps->vui.timing_info_present_flag;
    *scale = sps->vui.time_scale;
    *tick = sps->vui.num_units_in_tick;
    return true;
}

bool META(guess)(uint64_t h, uint64_t profile, uint64_t rate, uint64_t fps,
                 uint64_t w, uint64_t height, uint64_t dpb, uint64_t *level)
{
    const H264LevelDescriptor *desc = ff_h264_guess_level(profile, rate, fps, w, height, dpb);
    *level = desc ? desc->level_idc : 62;
    if (!desc)
        av_log(metadata_job(h)->bsf, AV_LOG_WARNING,
               "Stream does not appear to conform to any level: using level 6.2.\n");
    return true;
}

bool META(profile)(uint64_t h, uint64_t *profile)
{
    *profile = META_SPS(h)->profile_idc;
    return true;
}

bool META(level)(uint64_t h, uint64_t level)
{
    META_SPS(h)->level_idc = level;
    return true;
}

bool META(constraint)(uint64_t h)
{
    META_SPS(h)->constraint_set3_flag = 1;
    return true;
}

bool META(fragment_options)(uint64_t h, uint64_t *first, uint64_t *key, uint64_t *user,
                            uint64_t *filler, uint64_t *orientation, uint64_t *level)
{
    const MetadataContext *ctx = META_CTX(h);
    const AVPacket *pkt = metadata_job(h)->pkt;
    *first = !ctx->done_first_au;
    *key = pkt && (pkt->flags & AV_PKT_FLAG_KEY);
    *user = !!ctx->sei_user_data;
    *filler = ctx->delete_filler;
    *orientation = ctx->display_orientation;
    *level = ctx->level;
    return true;
}

static bool add_sei(uint64_t h, int type, void *payload, const char *description)
{
    MetadataJob *job = metadata_job(h);
    int ret = ff_cbs_sei_add_message(META_CTX(h)->common.output, job->fragment, 1,
                                     type, payload, NULL);
    if (ret < 0)
        av_log(job->bsf, AV_LOG_ERROR, "Failed to add %s SEI message to access unit.\n", description);
    return metadata_result(job, ret);
}

bool META(user)(uint64_t h)
{
    return add_sei(h, SEI_TYPE_USER_DATA_UNREGISTERED, &META_CTX(h)->sei_user_data_payload,
                   "user data");
}

bool META(delete_sei)(uint64_t h, uint64_t kind)
{
    ff_cbs_sei_delete_message_type(META_CTX(h)->common.output, metadata_job(h)->fragment, kind);
    return true;
}

bool META(finish)(uint64_t h)
{
    META_CTX(h)->done_first_au = 1;
    return true;
}

bool META(next_orientation)(uint64_t h, uint64_t prev, uint64_t *found, uint64_t *message,
                            uint64_t *rotation, uint64_t *horizontal, uint64_t *vertical)
{
    SEIRawMessage *iter = (SEIRawMessage *)(uintptr_t)prev;
    *found = ff_cbs_sei_find_message(META_CTX(h)->common.output, metadata_job(h)->fragment,
                                     SEI_TYPE_DISPLAY_ORIENTATION, &iter) == 0;
    const H264RawSEIDisplayOrientation *d = *found ? iter->payload : NULL;
    *message = (uintptr_t)iter;
    *rotation = d ? d->anticlockwise_rotation : 0;
    *horizontal = d ? d->hor_flip : 0;
    *vertical = d ? d->ver_flip : 0;
    return true;
}

bool META(attach_matrix)(uint64_t h, uint64_t degrees, uint64_t horizontal, uint64_t vertical)
{
    MetadataJob *job = metadata_job(h);
    int32_t *matrix = av_malloc(9 * sizeof(*matrix));
    if (!matrix)
        return metadata_result(job, AVERROR(ENOMEM));
    av_display_rotation_set(matrix, av_int2double(degrees));
    av_display_matrix_flip(matrix, horizontal, vertical);
    if (av_packet_add_side_data(job->pkt, AV_PKT_DATA_DISPLAYMATRIX,
                                (uint8_t *)matrix, 9 * sizeof(*matrix)) < 0) {
        av_log(job->bsf, AV_LOG_ERROR, "Failed to attach extracted displaymatrix side data to packet.\n");
        av_free(matrix);
        return metadata_result(job, AVERROR(ENOMEM));
    }
    return true;
}

bool META(remove_orientation)(uint64_t h)
{
    return META(delete_sei)(h, SEI_TYPE_DISPLAY_ORIENTATION);
}

bool META(matrix)(uint64_t h, uint64_t *present, uint64_t *x, uint64_t *y,
                  uint64_t *hsign, uint64_t *vsign, uint64_t *projective)
{
    size_t size;
    const uint8_t *data = av_packet_get_side_data(metadata_job(h)->pkt, AV_PKT_DATA_DISPLAYMATRIX, &size);
    int32_t m[9] = { 0 };
    *present = data && size >= sizeof(m);
    if (*present)
        memcpy(m, data, sizeof(m));
    *x = (uint32_t)m[0];
    *y = (uint32_t)m[3];
    *hsign = m[0] < 0;
    *vsign = m[4] < 0;
    *projective = m[2] | m[5] | m[6] | m[7];
    return true;
}

bool META(matrix_warning)(uint64_t h)
{
    av_log(metadata_job(h)->bsf, AV_LOG_WARNING,
           "Input display matrix is not representable in H.264 parameters.\n");
    return true;
}

bool META(hypot)(uint64_t x, uint64_t y, uint64_t *r)
{
    *r = av_double2int(hypot(av_int2double(x), av_int2double(y)));
    return true;
}

bool META(atan2)(uint64_t y, uint64_t x, uint64_t *r)
{
    *r = av_double2int(atan2(av_int2double(y), av_int2double(x)));
    return true;
}

bool META(rint)(uint64_t bits, uint64_t *r)
{
    *r = (uint16_t)rint(av_int2double(bits));
    return true;
}

bool META(orientation_options)(uint64_t h, uint64_t *degrees, uint64_t *flips)
{
    *degrees = av_double2int(META_CTX(h)->rotate);
    *flips = META_CTX(h)->flip;
    return true;
}

bool META(payload)(uint64_t h, uint64_t *hf, uint64_t *vf, uint64_t *rotation)
{
    const H264RawSEIDisplayOrientation *d = &META_CTX(h)->display_orientation_payload;
    *hf = d->hor_flip;
    *vf = d->ver_flip;
    *rotation = d->anticlockwise_rotation;
    return true;
}

bool META(insert_orientation)(uint64_t h, uint64_t hf, uint64_t vf, uint64_t rotation)
{
    H264RawSEIDisplayOrientation *d = &META_CTX(h)->display_orientation_payload;
    d->hor_flip = hf;
    d->ver_flip = vf;
    d->anticlockwise_rotation = rotation;
    d->display_orientation_repetition_period = 1;
    return add_sei(h, SEI_TYPE_DISPLAY_ORIENTATION, d, "display orientation");
}

static int h264_metadata_update_fragment(AVBSFContext *bsf, AVPacket *pkt,
                                         CodedBitstreamFragment *au)
{
    const MetadataContext *ctx = bsf->priv_data;
    MetadataJob job = { bsf, pkt, au, AVERROR_INVALIDDATA };
    return vive_h264_metadata_fragment((uintptr_t)&job, au->nb_units, !!pkt, ctx->aud)
           ? 0 : job.error;
}
