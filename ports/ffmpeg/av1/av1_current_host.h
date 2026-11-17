/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_context_api.h"

bool ff_vive_av1c_bind(uint64_t codec)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = c->priv_data;
    av1_frame_unref(&s->cur_frame);
    s->cur_frame.header_ref = av_refstruct_ref(s->header_ref);
    s->cur_frame.raw_frame_header = s->raw_frame_header;
    return true;
}

bool ff_vive_av1c_grow(uint64_t codec, uint64_t count, uint64_t *status)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = c->priv_data;
    *status = av_reallocp_array(&s->tile_group_info, count, sizeof(*s->tile_group_info));
    return true;
}

bool ff_vive_av1c_tiles(uint64_t codec, uint64_t count)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = c->priv_data;
    s->tile_num = count;
    return true;
}

bool ff_vive_av1c_negotiate(uint64_t codec, uint64_t *status)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    *status = get_pixel_format(c);
    return true;
}

bool ff_vive_av1c_has_params(uint64_t codec, uint64_t *present)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    *present = !!FF_HW_HAS_CB(c, decode_params);
    return true;
}

bool ff_vive_av1c_params(uint64_t codec, uint64_t *status)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = c->priv_data;
    *status = FF_HW_CALL(c, decode_params, AV1_OBU_SEQUENCE_HEADER, s->seq_data_ref->data, s->seq_data_ref->size);
    return true;
}

bool ff_vive_av1c_frame_size(uint64_t codec, uint64_t *current_w, uint64_t *current_h)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    *current_w = c->width;
    *current_h = c->height;
    return true;
}

bool ff_vive_av1c_sar(uint64_t codec, uint64_t sar_num, uint64_t sar_den, uint64_t *status)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    AVRational sar = {sar_num, sar_den};
    *status = av_cmp_q(c->sample_aspect_ratio, sar) ? ff_set_sar(c, sar) : 0;
    return true;
}

bool ff_vive_av1c_buffer(uint64_t codec, uint64_t *status)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = c->priv_data;
    *status = ff_progress_frame_get_buffer(c, &s->cur_frame.pf, AV_GET_BUFFER_FLAG_REF);
    return true;
}

bool ff_vive_av1c_kind(uint64_t codec, uint64_t key, uint64_t picture)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = c->priv_data;
    static const enum AVPictureType kinds[] = {AV_PICTURE_TYPE_NONE, AV_PICTURE_TYPE_I, AV_PICTURE_TYPE_P, AV_PICTURE_TYPE_SP};
    AVFrame *frame = s->cur_frame.f;
    if (key) frame->flags |= AV_FRAME_FLAG_KEY;
    else frame->flags &= ~AV_FRAME_FLAG_KEY;
    if (picture) frame->pict_type = kinds[picture];
    return true;
}

bool ff_vive_av1c_private(uint64_t codec, uint64_t *status)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = c->priv_data;
    *status = ff_hwaccel_frame_priv_alloc(c, &s->cur_frame.hwaccel_picture_private);
    return true;
}

bool ff_vive_av1c_unref(uint64_t codec)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = c->priv_data;
    av1_frame_unref(&s->cur_frame);
    return true;
}

bool ff_vive_av1c_properties(uint64_t codec)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = c->priv_data;
    av1_derive_frame(s);
    return true;
}

bool ff_vive_av1c_error(uint64_t codec, uint64_t reason)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    static const char *const messages[] = {"Failed to init tile data.", "Failed to get pixel format.", "HW accel decode params fail.",
                                          "Failed to update context with frame header", "Failed to allocate space for current frame."};
    av_log(c, AV_LOG_ERROR, "%s\n", messages[reason]);
    return true;
}

static int get_current_frame(AVCodecContext *c)
{
    AV1DecContext *s = c->priv_data;
    const AV1RawFrameHeader *h = s->raw_frame_header;
    uint64_t status;
    return vive_av1_current_frame((uintptr_t)c, h->frame_type, c->skip_frame, h->tile_cols, h->tile_rows, s->tile_num,
                                  s->pix_fmt == AV_PIX_FMT_NONE, h->frame_width_minus_1, h->frame_height_minus_1,
                                  h->render_width_minus_1, h->render_height_minus_1, &status)
        ? (int)status : AVERROR_INVALIDDATA;
}
