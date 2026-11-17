/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_lcevc_runtime.h>

typedef struct FFViveLCEVCRuntime {
    void *logctx;
    FFLCEVCContext *lcevc, **out_context;
    FFLCEVCFrame *fc;
    AVFrame *frame, *clone;
    const AVFrame *input;
    const AVFrameSideData *side;
    LCEVC_PictureHandle picture;
    LCEVC_PictureDesc desc;
    LCEVC_PicturePlaneDesc planes[AV_VIDEO_MAX_PLANES];
    LCEVC_DecodeInformation info;
    LCEVCRawProcessBlock *block;
    int *width, *height;
} FFViveLCEVCRuntime;

static FFViveLCEVCRuntime *lcr(uint64_t h)
{
    return (FFViveLCEVCRuntime *)(uintptr_t)h;
}

static LCEVC_ColorFormat lcr_format(enum AVPixelFormat format)
{
    switch (format) {
    case AV_PIX_FMT_YUV420P:   return LCEVC_I420_8;
    case AV_PIX_FMT_YUV420P10: return LCEVC_I420_10_LE;
    case AV_PIX_FMT_NV12:      return LCEVC_NV12_8;
    case AV_PIX_FMT_NV21:      return LCEVC_NV21_8;
    case AV_PIX_FMT_GRAY8:     return LCEVC_GRAY_8;
    default:                   return LCEVC_ColorFormat_Unknown;
    }
}

static void lcr_event(LCEVC_DecoderHandle decoder, LCEVC_Event event, LCEVC_PictureHandle pic,
                      const LCEVC_DecodeInformation *info, const uint8_t *message, uint32_t size, void *logctx)
{
    if (event == LCEVC_Log)
        av_log(logctx, AV_LOG_INFO, "%s\n", message);
}

bool ff_vive_lcr_decoder(uint64_t h)
{
    return LCEVC_CreateDecoder(&lcr(h)->lcevc->decoder, (LCEVC_AccelContextHandle){0}) == LCEVC_Success;
}

bool ff_vive_lcr_log_level(uint64_t h, uint64_t level)
{
    LCEVC_ConfigureDecoderInt(lcr(h)->lcevc->decoder, "log_level", level);
    return true;
}

bool ff_vive_lcr_log_events(uint64_t h)
{
    const int32_t event = LCEVC_Log;
    LCEVC_ConfigureDecoderIntArray(lcr(h)->lcevc->decoder, "events", 1, &event);
    return true;
}

bool ff_vive_lcr_register_log(uint64_t h)
{
    LCEVC_SetDecoderEventCallback(lcr(h)->lcevc->decoder, lcr_event, lcr(h)->logctx);
    return true;
}

bool ff_vive_lcr_initialize(uint64_t h)
{
    return LCEVC_InitializeDecoder(lcr(h)->lcevc->decoder) == LCEVC_Success;
}

bool ff_vive_lcr_initialized(uint64_t h)
{
    lcr(h)->lcevc->initialized = 1;
    return true;
}

bool ff_vive_lcr_report(uint64_t h, uint64_t initializing)
{
    av_log(lcr(h)->logctx, AV_LOG_ERROR, "Failed to %s LCEVC decoder\n",
           initializing ? "initialize" : "create");
    return true;
}

bool ff_vive_lcr_destroy(uint64_t h)
{
    LCEVC_DestroyDecoder(lcr(h)->lcevc->decoder);
    return true;
}

bool ff_vive_lcr_side_data(uint64_t h, uint64_t *present)
{
    FFViveLCEVCRuntime *j = lcr(h);
    av_assert0(j->fc->frame);
    j->side = av_frame_get_side_data(j->frame, AV_FRAME_DATA_LCEVC);
    *present = j->side != NULL;
    return true;
}

bool ff_vive_lcr_enhancement(uint64_t h)
{
    FFViveLCEVCRuntime *j = lcr(h);
    return LCEVC_SendDecoderEnhancementData(j->lcevc->decoder, j->frame->pts,
                                           j->side->data, j->side->size) == LCEVC_Success;
}

bool ff_vive_lcr_source(uint64_t h, uint64_t base, uint64_t *w, uint64_t *height, uint64_t *left,
                        uint64_t *right, uint64_t *top, uint64_t *bottom)
{
    FFViveLCEVCRuntime *j = lcr(h);
    const AVFrame *source = j->input = base ? j->frame : j->fc->frame;
    j->picture = (LCEVC_PictureHandle){0};
    *w = source->width;
    *height = source->height;
    *left = source->crop_left;
    *right = source->crop_right;
    *top = source->crop_top;
    *bottom = source->crop_bottom;
    return true;
}

bool ff_vive_lcr_describe(uint64_t h, uint64_t width, uint64_t height)
{
    FFViveLCEVCRuntime *j = lcr(h);
    return LCEVC_DefaultPictureDesc(&j->desc, lcr_format(j->input->format), width, height) == LCEVC_Success;
}

bool ff_vive_lcr_base_props(uint64_t h)
{
    FFViveLCEVCRuntime *j = lcr(h);
    j->desc.cropTop = j->input->crop_top;
    j->desc.cropBottom = j->input->crop_bottom;
    j->desc.cropLeft = j->input->crop_left;
    j->desc.cropRight = j->input->crop_right;
    j->desc.sampleAspectRatioNum = j->input->sample_aspect_ratio.num;
    j->desc.sampleAspectRatioDen = j->input->sample_aspect_ratio.den;
    return true;
}

bool ff_vive_lcr_plane(uint64_t h, uint64_t index)
{
    FFViveLCEVCRuntime *j = lcr(h);
    j->planes[index].firstSample = j->input->data[index];
    j->planes[index].rowByteStride = j->input->linesize[index];
    return true;
}

bool ff_vive_lcr_picture(uint64_t h)
{
    FFViveLCEVCRuntime *j = lcr(h);
    return LCEVC_AllocPictureExternal(j->lcevc->decoder, &j->desc, NULL, j->planes, &j->picture) == LCEVC_Success;
}

bool ff_vive_lcr_clone(uint64_t h)
{
    FFViveLCEVCRuntime *j = lcr(h);
    j->clone = av_frame_clone(j->frame);
    return j->clone != NULL;
}

bool ff_vive_lcr_user_data(uint64_t h)
{
    FFViveLCEVCRuntime *j = lcr(h);
    return LCEVC_SetPictureUserData(j->lcevc->decoder, j->picture, j->clone) == LCEVC_Success;
}

bool ff_vive_lcr_send_base(uint64_t h)
{
    FFViveLCEVCRuntime *j = lcr(h);
    return LCEVC_SendDecoderBase(j->lcevc->decoder, j->frame->pts, j->picture, -1, j->clone) == LCEVC_Success;
}

bool ff_vive_lcr_send_output(uint64_t h)
{
    FFViveLCEVCRuntime *j = lcr(h);
    return LCEVC_SendDecoderPicture(j->lcevc->decoder, j->picture) == LCEVC_Success;
}

bool ff_vive_lcr_free_picture(uint64_t h)
{
    FFViveLCEVCRuntime *j = lcr(h);
    return LCEVC_FreePicture(j->lcevc->decoder, j->picture) == LCEVC_Success;
}

bool ff_vive_lcr_free_clone(uint64_t h)
{
    av_frame_free(&lcr(h)->clone);
    return true;
}

bool ff_vive_lcr_receive_output(uint64_t h)
{
    FFViveLCEVCRuntime *j = lcr(h);
    return LCEVC_ReceiveDecoderPicture(j->lcevc->decoder, &j->picture, &j->info) == LCEVC_Success;
}

bool ff_vive_lcr_output_desc(uint64_t h, uint64_t *w, uint64_t *height, uint64_t *left,
                             uint64_t *right, uint64_t *top, uint64_t *bottom)
{
    FFViveLCEVCRuntime *j = lcr(h);
    if (LCEVC_GetPictureDesc(j->lcevc->decoder, j->picture, &j->desc) != LCEVC_Success)
        return false;
    *w = j->desc.width;
    *height = j->desc.height;
    *left = j->desc.cropLeft;
    *right = j->desc.cropRight;
    *top = j->desc.cropTop;
    *bottom = j->desc.cropBottom;
    return true;
}

bool ff_vive_lcr_move_output(uint64_t h, uint64_t width, uint64_t height)
{
    FFViveLCEVCRuntime *j = lcr(h);
    AVFrame *out = j->frame;
    av_frame_unref(out);
    av_frame_copy_props(j->fc->frame, j->info.baseUserData);
    av_frame_move_ref(out, j->fc->frame);
    out->crop_top = j->desc.cropTop;
    out->crop_bottom = j->desc.cropBottom;
    out->crop_left = j->desc.cropLeft;
    out->crop_right = j->desc.cropRight;
    out->sample_aspect_ratio = (AVRational){ j->desc.sampleAspectRatioNum, j->desc.sampleAspectRatioDen };
    out->width = width;
    out->height = height;
    av_log(j->logctx, AV_LOG_DEBUG, "out PTS %"PRId64", %dx%d, %zu/%zu/%zu/%zu, SAR %d:%d, "
           "hasEnhancement %d, enhanced %d\n", out->pts, out->width, out->height,
           out->crop_top, out->crop_bottom, out->crop_left, out->crop_right,
           out->sample_aspect_ratio.num, out->sample_aspect_ratio.den, j->info.hasEnhancement, j->info.enhanced);
    return true;
}

bool ff_vive_lcr_receive_base(uint64_t h, uint64_t *state)
{
    FFViveLCEVCRuntime *j = lcr(h);
    LCEVC_ReturnCode ret = LCEVC_ReceiveDecoderBase(j->lcevc->decoder, &j->picture);
    *state = ret == LCEVC_Success ? 0 : (ret == LCEVC_Again ? 1 : 2);
    return true;
}

bool ff_vive_lcr_get_clone(uint64_t h)
{
    FFViveLCEVCRuntime *j = lcr(h);
    j->clone = NULL;
    LCEVC_GetPictureUserData(j->lcevc->decoder, j->picture, (void **)&j->clone);
    return true;
}

bool ff_vive_lcr_remove(uint64_t h)
{
    av_frame_remove_side_data(lcr(h)->frame, AV_FRAME_DATA_LCEVC);
    return true;
}

int ff_lcevc_process(void *logctx, AVFrame *frame)
{
    FrameDecodeData *fdd = frame->private_ref;
    FFLCEVCFrame *fc = fdd->post_process_opaque;
    FFViveLCEVCRuntime j = { .logctx = logctx, .frame = frame, .lcevc = fc->lcevc, .fc = fc };
    uint64_t status;
    if (!vive_lcr_process((uintptr_t)&j, j.lcevc->initialized, AV_VIDEO_MAX_PLANES,
                          AVERROR_EXTERNAL, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
