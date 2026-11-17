/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_lcevc_decode_frames.h>

typedef struct FFViveLCEVCFrames {
    AVCodecContext *avctx;
    DecodeContext *dc;
    const DecodeContext *source;
    AVFrame *base;
    FFLCEVCFrame *output;
} FFViveLCEVCFrames;

static FFViveLCEVCFrames *lcdf(uint64_t h)
{
    return (FFViveLCEVCFrames *)(uintptr_t)h;
}

bool ff_vive_lcdf_open_decoder(uint64_t h, uint64_t *status)
{
    FFViveLCEVCFrames *j = lcdf(h);
    *status = ff_lcevc_alloc(&j->dc->lcevc.ctx, j->avctx);
    return true;
}

static int lcdf_open_decoder(AVCodecContext *avctx)
{
    FFViveLCEVCFrames j = { .avctx = avctx, .dc = decode_ctx(avctx->internal) };
    uint64_t ret;
    if (!vive_lcdf_open((uintptr_t)&j, avctx->codec_type == AVMEDIA_TYPE_VIDEO,
                        !!(avctx->export_side_data & AV_CODEC_EXPORT_DATA_ENHANCEMENTS),
                        !!(avctx->err_recognition & AV_EF_EXPLODE), &ret))
        return AVERROR_BUG;
    return (int)(int64_t)ret;
}

bool ff_vive_lcdf_side_data(uint64_t h, uint64_t *present)
{
    *present = av_frame_get_side_data(lcdf(h)->base, AV_FRAME_DATA_LCEVC) != NULL;
    return true;
}

bool ff_vive_lcdf_active(uint64_t h, uint64_t flag)
{
    lcdf(h)->dc->lcevc.frame = flag;
    return true;
}

bool ff_vive_lcdf_parse(uint64_t h, uint64_t *status, uint64_t *width, uint64_t *height)
{
    FFViveLCEVCFrames *j = lcdf(h);
    *status = ff_lcevc_parse_frame(j->dc->lcevc.ctx, j->base,
                                   &j->dc->lcevc.width, &j->dc->lcevc.height, j->avctx);
    *width = j->dc->lcevc.width;
    *height = j->dc->lcevc.height;
    return true;
}

bool ff_vive_lcdf_save_base(uint64_t h)
{
    FFViveLCEVCFrames *j = lcdf(h);
    j->dc->lcevc.base_width = j->base->width;
    j->dc->lcevc.base_height = j->base->height;
    return true;
}

bool ff_vive_lcdf_dimensions(uint64_t h, uint64_t w, uint64_t ht)
{
    AVFrame *frame = lcdf(h)->base;
    frame->width = w;
    frame->height = ht;
    return true;
}

static int update_frame_props(AVCodecContext *avctx, AVFrame *frame)
{
    FFViveLCEVCFrames j = { .avctx = avctx, .dc = decode_ctx(avctx->internal), .base = frame };
    uint64_t ret;
    if (!vive_lcdf_prepare((uintptr_t)&j, j.dc->lcevc.ctx != NULL, avctx->codec_type == AVMEDIA_TYPE_VIDEO, &ret))
        return AVERROR_BUG;
    return (int)(int64_t)ret;
}

bool ff_vive_lcdf_new_holder(uint64_t h)
{
    FFViveLCEVCFrames *j = lcdf(h);
    j->output = av_mallocz(sizeof(*j->output));
    return j->output != NULL;
}

bool ff_vive_lcdf_new_frame(uint64_t h)
{
    FFLCEVCFrame *out = lcdf(h)->output;
    out->frame = av_frame_alloc();
    return out->frame != NULL;
}

bool ff_vive_lcdf_free_holder(uint64_t h)
{
    av_free(lcdf(h)->output);
    return true;
}

bool ff_vive_lcdf_retain(uint64_t h)
{
    FFViveLCEVCFrames *j = lcdf(h);
    j->output->lcevc = av_refstruct_ref(j->dc->lcevc.ctx);
    return true;
}

bool ff_vive_lcdf_output_format(uint64_t h, uint64_t w, uint64_t ht)
{
    FFViveLCEVCFrames *j = lcdf(h);
    j->output->frame->width = w;
    j->output->frame->height = ht;
    j->output->frame->format = j->base->format;
    return true;
}

bool ff_vive_lcdf_restore_base(uint64_t h)
{
    FFViveLCEVCFrames *j = lcdf(h);
    j->base->width = j->dc->lcevc.base_width;
    j->base->height = j->dc->lcevc.base_height;
    return true;
}

bool ff_vive_lcdf_allocate_output(uint64_t h, uint64_t *status)
{
    FFViveLCEVCFrames *j = lcdf(h);
    *status = j->avctx->get_buffer2(j->avctx, j->output->frame, 0);
    return true;
}

bool ff_vive_lcdf_release_frame(uint64_t h)
{
    ff_lcevc_unref(lcdf(h)->output);
    return true;
}

bool ff_vive_lcdf_validate(uint64_t h)
{
    FFViveLCEVCFrames *j = lcdf(h);
    validate_avframe_allocation(j->avctx, j->output->frame);
    return true;
}

bool ff_vive_lcdf_attach(uint64_t h)
{
    FFViveLCEVCFrames *j = lcdf(h);
    FrameDecodeData *fdd = j->base->private_ref;
    fdd->post_process_opaque = j->output;
    fdd->post_process_opaque_free = ff_lcevc_unref;
    fdd->post_process = ff_lcevc_process;
    return true;
}

static int attach_post_process_data(AVCodecContext *avctx, AVFrame *frame)
{
    FFViveLCEVCFrames j = { .avctx = avctx, .dc = decode_ctx(avctx->internal), .base = frame };
    uint64_t ret;
    if (!vive_lcdf_attach((uintptr_t)&j, j.dc->lcevc.frame, j.dc->lcevc.width, j.dc->lcevc.height,
                          AVERROR(ENOMEM), &ret))
        return AVERROR_BUG;
    return (int)(int64_t)ret;
}

bool ff_vive_lcdf_copy_decoder(uint64_t h)
{
    FFViveLCEVCFrames *j = lcdf(h);
    av_refstruct_replace(&j->dc->lcevc.ctx, j->source->lcevc.ctx);
    return true;
}

bool ff_vive_lcdf_copy_dimensions(uint64_t h)
{
    FFViveLCEVCFrames *j = lcdf(h);
    j->dc->lcevc.width = j->source->lcevc.width;
    j->dc->lcevc.height = j->source->lcevc.height;
    return true;
}

bool ff_vive_lcdf_release_decoder(uint64_t h)
{
    av_refstruct_unref(&lcdf(h)->dc->lcevc.ctx);
    return true;
}
