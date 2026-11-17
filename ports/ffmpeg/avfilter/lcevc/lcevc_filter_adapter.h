/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_lcevc_filter.h>

typedef struct FFViveLCEVCFilter {
    AVFilterContext *ctx;
    LCEVCContext *s;
    AVFilterLink *inlink, *outlink;
    AVFrame *in, *out, *base;
    LCEVC_PictureHandle picture;
    LCEVC_PictureDesc desc;
    LCEVC_PicturePlaneDesc planes[AV_VIDEO_MAX_PLANES];
    LCEVC_DecodeInformation info;
    const AVFrameSideData *sd;
} FFViveLCEVCFilter;

static FFViveLCEVCFilter *lf(uint64_t j)
{
    return (FFViveLCEVCFilter *)(uintptr_t)j;
}

static unsigned lf_status(LCEVC_ReturnCode code)
{
    return code == LCEVC_Success ? 0 : code == LCEVC_Again ? 1 : 2;
}

static bool lf_check(FFViveLCEVCFilter *f, LCEVC_ReturnCode code, const char *operation)
{
    if (code == LCEVC_Success)
        return true;
    av_log(f->ctx, AV_LOG_ERROR, "%s failed\n", operation);
    return false;
}

static LCEVC_ColorFormat lf_format(enum AVPixelFormat fmt)
{
    switch (fmt) {
    case AV_PIX_FMT_YUV420P:    return LCEVC_I420_8;
    case AV_PIX_FMT_YUV420P10LE:return LCEVC_I420_10_LE;
    case AV_PIX_FMT_NV12:       return LCEVC_NV12_8;
    case AV_PIX_FMT_NV21:       return LCEVC_NV21_8;
    case AV_PIX_FMT_GRAY8:      return LCEVC_GRAY_8;
    case AV_PIX_FMT_GRAY10LE:   return LCEVC_GRAY_10_LE;
    default:                    return LCEVC_ColorFormat_Unknown;
    }
}

static LCEVC_ColorRange lf_color_range(enum AVColorRange range)
{
    return range == AVCOL_RANGE_MPEG ? LCEVC_ColorRange_Limited :
           range == AVCOL_RANGE_JPEG ? LCEVC_ColorRange_Full : LCEVC_ColorRange_Unknown;
}

static enum AVColorRange lf_av_range(LCEVC_ColorRange range)
{
    return range == LCEVC_ColorRange_Limited ? AVCOL_RANGE_MPEG :
           range == LCEVC_ColorRange_Full ? AVCOL_RANGE_JPEG : AVCOL_RANGE_UNSPECIFIED;
}

static void lf_log(LCEVC_DecoderHandle dec, LCEVC_Event event, LCEVC_PictureHandle picture,
                   const LCEVC_DecodeInformation *info, const uint8_t *data, uint32_t size, void *opaque)
{
    uint64_t valid;
    if (event == LCEVC_Log && vive_lcevf_log_text(data, size, &valid) && valid)
        av_log(opaque, AV_LOG_INFO, "LCEVC Log: %.*s\n", (int)FFMIN(size, INT_MAX), (const char *)data);
}

bool ff_vive_lf_create(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    f->s->created = lf_check(f, LCEVC_CreateDecoder(&f->s->decoder, (LCEVC_AccelContextHandle){0}),
                             "LCEVC_CreateDecoder");
    return f->s->created;
}

bool ff_vive_lf_log_level(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    return lf_check(f, LCEVC_ConfigureDecoderInt(f->s->decoder, "log_level", 4), "LCEVC_ConfigureDecoderInt");
}
bool ff_vive_lf_events(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    const int32_t event = LCEVC_Log;
    return lf_check(f, LCEVC_ConfigureDecoderIntArray(f->s->decoder, "events", 1, &event),
                    "LCEVC_ConfigureDecoderIntArray");
}
bool ff_vive_lf_callback(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    return lf_check(f, LCEVC_SetDecoderEventCallback(f->s->decoder, lf_log, f->ctx), "LCEVC_SetDecoderEventCallback");
}
bool ff_vive_lf_start(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    f->s->initialized = lf_check(f, LCEVC_InitializeDecoder(f->s->decoder), "LCEVC_InitializeDecoder");
    return f->s->initialized;
}
bool ff_vive_lf_synchronize(uint64_t j)
{
    LCEVC_SynchronizeDecoder(lf(j)->s->decoder, true);
    return true;
}
bool ff_vive_lf_destroy(uint64_t j)
{
    LCEVCContext *s = lf(j)->s;
    LCEVC_DestroyDecoder(s->decoder);
    s->created = s->initialized = 0;
    return true;
}
bool ff_vive_lf_receive_base(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    f->picture.hdl = UINTPTR_MAX;
    LCEVC_ReceiveDecoderBase(f->s->decoder, &f->picture);
    return f->picture.hdl != UINTPTR_MAX;
}
bool ff_vive_lf_reclaim_base(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    f->base = NULL;
    LCEVC_GetPictureUserData(f->s->decoder, f->picture, (void **)&f->base);
    return true;
}
bool ff_vive_lf_release_picture(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    LCEVC_FreePicture(f->s->decoder, f->picture);
    return true;
}
bool ff_vive_lf_release_base(uint64_t j)
{
    av_frame_free(&lf(j)->base);
    return true;
}
bool ff_vive_lf_clear_pending(uint64_t j)
{
    av_frame_free(&lf(j)->s->retry);
    av_frame_free(&lf(j)->s->pending);
    return true;
}
bool ff_vive_lf_downstream(uint64_t j, uint64_t *code)
{
    *code = ff_outlink_get_status(lf(j)->outlink);
    return true;
}
bool ff_vive_lf_stop_input(uint64_t j, uint64_t code)
{
    ff_inlink_set_status(lf(j)->inlink, (int)code);
    return true;
}
bool ff_vive_lf_take(uint64_t j, uint64_t *code)
{
    FFViveLCEVCFilter *f = lf(j);
    if (f->s->retry) {
        f->in = f->s->retry;
        f->s->retry = NULL;
        f->s->retry_enhanced = 0;
        *code = 1;
    } else {
        *code = ff_inlink_consume_frame(f->inlink, &f->in);
    }
    return true;
}
bool ff_vive_lf_retry(uint64_t j, uint64_t enhanced)
{
    lf(j)->s->retry = lf(j)->in;
    lf(j)->s->retry_enhanced = enhanced;
    return true;
}
bool ff_vive_lf_drop_input(uint64_t j)
{
    av_frame_free(&lf(j)->in);
    return true;
}
bool ff_vive_lf_ack(uint64_t j, uint64_t *ended, uint64_t *status, uint64_t *pts)
{
    int s;
    int64_t t;
    *ended = !!ff_inlink_acknowledge_status(lf(j)->inlink, &s, &t);
    *status = s;
    *pts = t;
    return true;
}
bool ff_vive_lf_end(uint64_t j, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(lf(j)->outlink, (int)status, (int64_t)pts);
    return true;
}
bool ff_vive_lf_wanted(uint64_t j, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(lf(j)->outlink);
    return true;
}
bool ff_vive_lf_request(uint64_t j)
{
    ff_inlink_request_frame(lf(j)->inlink);
    return true;
}
bool ff_vive_lf_input_shape(uint64_t j, uint64_t *w, uint64_t *h, uint64_t *num, uint64_t *den)
{
    const AVFrame *in = lf(j)->in;
    *w = in->width; *h = in->height;
    *num = in->sample_aspect_ratio.num; *den = in->sample_aspect_ratio.den;
    return true;
}
bool ff_vive_lf_link_shape(uint64_t j, uint64_t *w, uint64_t *h, uint64_t *num, uint64_t *den)
{
    AVFilterLink *link = lf(j)->inlink;
    *w = link->w; *h = link->h;
    *num = link->sample_aspect_ratio.num; *den = link->sample_aspect_ratio.den;
    return true;
}
static void lf_geometry(LCEVCContext *s, AVFilterLink *outlink, uint64_t w, uint64_t h)
{
    outlink->w = s->w = w;
    outlink->h = s->h = h;
    outlink->sample_aspect_ratio = (AVRational){0, 1};
}
bool ff_vive_lf_update_input(uint64_t j, uint64_t w, uint64_t h)
{
    FFViveLCEVCFilter *f = lf(j);
    f->inlink->w = f->in->width;
    f->inlink->h = f->in->height;
    f->inlink->sample_aspect_ratio = f->in->sample_aspect_ratio;
    lf_geometry(f->s, f->outlink, w, h);
    return true;
}
bool ff_vive_lf_dimensions(uint64_t j, uint64_t base, uint64_t *w, uint64_t *h, uint64_t *left,
                           uint64_t *right, uint64_t *top, uint64_t *bottom)
{
    const AVFrame *frame = base ? lf(j)->in : lf(j)->out;
    *w = frame->width; *h = frame->height;
    *left = frame->crop_left; *right = frame->crop_right; *top = frame->crop_top; *bottom = frame->crop_bottom;
    return true;
}
bool ff_vive_lf_desc(uint64_t j, uint64_t base, uint64_t w, uint64_t h)
{
    FFViveLCEVCFilter *f = lf(j);
    return lf_check(f, LCEVC_DefaultPictureDesc(&f->desc, lf_format((base ? f->in : f->out)->format), w, h),
                    "LCEVC_DefaultPictureDesc");
}
bool ff_vive_lf_input_props(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    LCEVC_PictureDesc *d = &f->desc;
    const AVFrame *in = f->in;
    d->cropTop = in->crop_top; d->cropBottom = in->crop_bottom;
    d->cropLeft = in->crop_left; d->cropRight = in->crop_right;
    d->sampleAspectRatioNum = in->sample_aspect_ratio.num;
    d->sampleAspectRatioDen = in->sample_aspect_ratio.den;
    d->colorRange = lf_color_range(in->color_range);
    d->colorPrimaries = (LCEVC_ColorPrimaries)in->color_primaries;
    d->matrixCoefficients = (LCEVC_MatrixCoefficients)in->colorspace;
    d->transferCharacteristics = (LCEVC_TransferCharacteristics)in->color_trc;
    av_log(f->ctx, AV_LOG_DEBUG, "in  PTS %"PRId64", %dx%d, %zu/%zu/%zu/%zu, SAR %d:%d\n",
           in->pts, in->width, in->height, in->crop_top, in->crop_bottom, in->crop_left, in->crop_right,
           in->sample_aspect_ratio.num, in->sample_aspect_ratio.den);
    return true;
}
bool ff_vive_lf_plane(uint64_t j, uint64_t base, uint64_t k)
{
    FFViveLCEVCFilter *f = lf(j);
    AVFrame *frame = base ? f->in : f->out;
    f->planes[k].firstSample = frame->data[k];
    f->planes[k].rowByteStride = frame->linesize[k];
    return true;
}
bool ff_vive_lf_alloc_picture(uint64_t j, uint64_t base)
{
    FFViveLCEVCFilter *f = lf(j);
    const char *what = base ? "LCEVC_AllocPictureExternal to allocate a buffer for a base frame" :
                              "LCEVC_AllocPictureExternal to allocate a buffer for an enhanced frame";
    return lf_check(f, LCEVC_AllocPictureExternal(f->s->decoder, &f->desc, NULL, f->planes, &f->picture), what);
}
bool ff_vive_lf_has_enhancement(uint64_t j, uint64_t *yes)
{
    FFViveLCEVCFilter *f = lf(j);
    f->sd = av_frame_get_side_data(f->in, AV_FRAME_DATA_LCEVC);
    *yes = !!f->sd;
    return true;
}
bool ff_vive_lf_enhance(uint64_t j, uint64_t *code)
{
    FFViveLCEVCFilter *f = lf(j);
    LCEVC_ReturnCode r = LCEVC_SendDecoderEnhancementData(f->s->decoder, f->in->pts, f->sd->data, f->sd->size);
    *code = lf_status(r);
    if (*code == 2)
        av_log(f->ctx, AV_LOG_ERROR, "LCEVC_SendDecoderEnhancementData failed\n");
    return true;
}
bool ff_vive_lf_user_data(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    return lf_check(f, LCEVC_SetPictureUserData(f->s->decoder, f->picture, f->in), "LCEVC_SetPictureUserData");
}
bool ff_vive_lf_send_base(uint64_t j, uint64_t *code)
{
    FFViveLCEVCFilter *f = lf(j);
    *code = lf_status(LCEVC_SendDecoderBase(f->s->decoder, f->in->pts, f->picture, -1, f->in));
    if (*code == 2)
        av_log(f->ctx, AV_LOG_ERROR, "LCEVC_SendDecoderBase failed\n");
    return true;
}
bool ff_vive_lf_need_destination(uint64_t j)
{
    lf(j)->s->needs_output = 1;
    return true;
}
bool ff_vive_lf_alloc_output(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    f->out = ff_get_video_buffer(f->outlink, f->s->w, f->s->h);
    return f->out != NULL;
}
bool ff_vive_lf_drop_output(uint64_t j)
{
    av_frame_free(&lf(j)->out);
    return true;
}
bool ff_vive_lf_send_output(uint64_t j, uint64_t *code)
{
    FFViveLCEVCFilter *f = lf(j);
    *code = lf_status(LCEVC_SendDecoderPicture(f->s->decoder, f->picture));
    if (*code == 2)
        av_log(f->ctx, AV_LOG_ERROR, "LCEVC_SendDecoderPicture failed\n");
    return true;
}
bool ff_vive_lf_hold_output(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    f->s->needs_output = 0;
    f->s->pending = f->out;
    f->out = NULL;
    return true;
}
bool ff_vive_lf_receive_output(uint64_t j, uint64_t *code, uint64_t *returned)
{
    FFViveLCEVCFilter *f = lf(j);
    f->picture = (LCEVC_PictureHandle){ .hdl = UINTPTR_MAX };
    LCEVC_ReturnCode r = LCEVC_ReceiveDecoderPicture(f->s->decoder, &f->picture, &f->info);
    *code = lf_status(r);
    *returned = f->picture.hdl != UINTPTR_MAX;
    if (*code == 2)
        av_log(f->ctx, AV_LOG_ERROR, "LCEVC_ReceiveDecoderPicture failed\n");
    return true;
}
bool ff_vive_lf_claim(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    f->out = f->s->pending;
    f->s->pending = NULL;
    return true;
}
bool ff_vive_lf_copy_props(uint64_t j, uint64_t *code)
{
    FFViveLCEVCFilter *f = lf(j);
    *code = av_frame_copy_props(f->out, (const AVFrame *)f->info.baseUserData);
    return true;
}
bool ff_vive_lf_remove_data(uint64_t j)
{
    av_frame_remove_side_data(lf(j)->out, AV_FRAME_DATA_LCEVC);
    return true;
}
bool ff_vive_lf_output_desc(uint64_t j)
{
    FFViveLCEVCFilter *f = lf(j);
    return lf_check(f, LCEVC_GetPictureDesc(f->s->decoder, f->picture, &f->desc), "LCEVC_GetPictureDesc");
}
bool ff_vive_lf_output_shape(uint64_t j, uint64_t *w, uint64_t *h, uint64_t *left,
                             uint64_t *right, uint64_t *top, uint64_t *bottom)
{
    const LCEVC_PictureDesc *d = &lf(j)->desc;
    *w = d->width; *h = d->height;
    *left = d->cropLeft; *right = d->cropRight; *top = d->cropTop; *bottom = d->cropBottom;
    return true;
}
bool ff_vive_lf_publish_desc(uint64_t j, uint64_t width, uint64_t height)
{
    FFViveLCEVCFilter *f = lf(j);
    AVFrame *out = f->out;
    const LCEVC_PictureDesc *d = &f->desc;
    out->crop_top = d->cropTop; out->crop_bottom = d->cropBottom;
    out->crop_left = d->cropLeft; out->crop_right = d->cropRight;
    out->sample_aspect_ratio = f->outlink->sample_aspect_ratio =
        (AVRational){d->sampleAspectRatioNum, d->sampleAspectRatioDen};
    out->color_range = lf_av_range(d->colorRange);
    out->color_primaries = (enum AVColorPrimaries)d->colorPrimaries;
    out->colorspace = (enum AVColorSpace)d->matrixCoefficients;
    out->color_trc = (enum AVColorTransferCharacteristic)d->transferCharacteristics;
    out->width = f->outlink->w = width;
    out->height = f->outlink->h = height;
    av_log(f->ctx, AV_LOG_DEBUG, "out PTS %"PRId64", %dx%d, %zu/%zu/%zu/%zu, SAR %d:%d, hasEnhancement %d, enhanced %d\n",
           out->pts, out->width, out->height, out->crop_top, out->crop_bottom, out->crop_left, out->crop_right,
           out->sample_aspect_ratio.num, out->sample_aspect_ratio.den, f->info.hasEnhancement, f->info.enhanced);
    return true;
}
bool ff_vive_lf_deliver(uint64_t j, uint64_t *code)
{
    FFViveLCEVCFilter *f = lf(j);
    AVFrame *out = f->out;
    f->out = NULL;
    *code = ff_filter_frame(f->outlink, out);
    return true;
}

static int config_props(AVFilterLink *out)
{
    const AVFilterLink *in = out->src->inputs[0];
    uint64_t w, h;
    if (!vive_lcevf_geometry(in->w, in->h, (int64_t)in->sample_aspect_ratio.den, &w, &h))
        return AVERROR_BUG;
    lf_geometry(out->src->priv, out, w, h);
    return 0;
}
static av_cold int init(AVFilterContext *ctx)
{
    FFViveLCEVCFilter f = { .ctx = ctx, .s = ctx->priv };
    return vive_lcevf_open((uintptr_t)&f) ? 0 : AVERROR_EXTERNAL;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    FFViveLCEVCFilter f = { .ctx = ctx, .s = ctx->priv };
    vive_lcevf_close((uintptr_t)&f, f.s->created, f.s->initialized);
}
static int activate(AVFilterContext *ctx)
{
    FFViveLCEVCFilter f = { .ctx = ctx, .s = ctx->priv, .inlink = ctx->inputs[0], .outlink = ctx->outputs[0] };
    uint64_t code;
    if (!vive_lcevf_activate((uintptr_t)&f, !!f.s->pending, f.s->needs_output, f.s->retry_enhanced,
                             AV_VIDEO_MAX_PLANES, AVERROR(EAGAIN),
                             AVERROR(ENOMEM), AVERROR_EXTERNAL, FFERROR_NOT_READY, &code))
        return AVERROR_BUG;
    return (int)(int64_t)code;
}
