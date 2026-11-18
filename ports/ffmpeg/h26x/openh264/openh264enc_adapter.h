/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_openh264.h>

typedef struct EncoderJob {
    AVCodecContext *ctx;
    SVCContext *state;
    SFrameBSInfo *bits;
    SEncParamExt *config;
    const AVFrame *frame;
    AVPacket *pkt;
    int *got;
    int lengths[MAX_LAYER_NUM_OF_FRAME];
} EncoderJob;

static EncoderJob *job(uint64_t h)
{
    return (EncoderJob *)(uintptr_t)h;
}

bool ff_ohe_note(uint64_t h, uint64_t event, uint64_t value)
{
    AVCodecContext *av = job(h)->ctx;
    const char *entropy = value ? "CABAC" : "CAVLC";
    switch (event) {
    case 0: av_log(av, AV_LOG_ERROR, "Unable to create encoder\n"); break;
    case 1: av_log(av, AV_LOG_ERROR, "Initialize failed\n"); break;
    case 2: av_log(av, AV_LOG_WARNING, "%d frames skipped\n", (int)value); break;
    case 3: av_log(av, AV_LOG_WARNING, "Unsupported avctx->profile: %d.\n", (int)value); break;
    case 4: av_log(av, AV_LOG_VERBOSE, "Using %s, select EProfileIdc PRO_HIGH in libopenh264.\n", entropy); break;
    case 5: av_log(av, AV_LOG_VERBOSE, "Using %s, select EProfileIdc PRO_MAIN in libopenh264.\n", entropy); break;
    case 6: av_log(av, AV_LOG_VERBOSE, "Using CAVLC, select EProfileIdc PRO_BASELINE in libopenh264.\n"); break;
    case 7: av_log(av, AV_LOG_WARNING, "Unsupported profile, select EProfileIdc PRO_BASELINE in libopenh264.\n"); break;
    case 8: av_log(av, AV_LOG_ERROR, "Invalid combination -slices %d and -max_nal_size %d.\n",
                   av->slices, job(h)->state->max_nal_size); break;
    case 9: av_log(av, AV_LOG_WARNING, "Slice count will be set automatically\n"); break;
    case 10: av_log(av, AV_LOG_ERROR, "Invalid -max_nal_size, specify a valid max_nal_size to use -slice_mode dyn\n"); break;
    case 11: av_log(av, AV_LOG_ERROR, "EncodeFrame failed\n"); break;
    case 12: av_log(av, AV_LOG_DEBUG, "frame skipped\n"); break;
    case 13: av_log(av, AV_LOG_DEBUG, "%d slices\n", (int)value); break;
    }
    return true;
}

bool ff_ohe_create(uint64_t h, uint64_t *rc)
{
    *rc = WelsCreateSVCEncoder(&job(h)->state->encoder);
    return true;
}

bool ff_ohe_configure(uint64_t h, uint64_t *rc)
{
    EncoderJob *j = job(h);
    SVCContext *s = j->state;
    AVCodecContext *av = j->ctx;
    SEncParamExt *param = j->config;
    ISVCEncoder *e = s->encoder;
    SSpatialLayerConfig *layer = &param->sSpatialLayers[0];
    int level = WELS_LOG_DETAIL;
    WelsTraceCallback callback = (WelsTraceCallback)ff_libopenh264_trace_callback;
    (*e)->SetOption(e, ENCODER_OPTION_TRACE_LEVEL, &level);
    (*e)->SetOption(e, ENCODER_OPTION_TRACE_CALLBACK, &callback);
    (*e)->SetOption(e, ENCODER_OPTION_TRACE_CALLBACK_CONTEXT, &av);
    (*e)->GetDefaultParams(e, param);

    uint64_t direct,target,maximum,lo,hi,profile,entropy,mode;
    if (!vive_oh_rate(av->framerate.num, av->framerate.den, av->bit_rate, av->rc_max_rate,
                      av->qmin, av->qmax, param->iMinQp, param->iMaxQp,
                      &direct,&target,&maximum,&lo,&hi))
        return false;
    param->fMaxFrameRate = direct ? av_q2d(av->framerate) : 1.0/av_q2d(av->time_base);
    param->iPicWidth = av->width;
    param->iPicHeight = av->height;
    param->iTargetBitrate = target;
    param->iMaxBitrate = maximum;
    param->iRCMode = s->rc_mode;
    param->iMinQp = lo;
    param->iMaxQp = hi;
    param->iTemporalLayerNum = 1;
    param->iSpatialLayerNum = 1;
    param->bEnableDenoise = 0;
    param->bEnableBackgroundDetection = 1;
    param->bEnableAdaptiveQuant = 1;
    param->bEnableFrameSkip = s->skip_frames;
    param->bEnableLongTermReference = 0;
    param->iLtrMarkPeriod = 30;
    if (av->gop_size >= 0)
        param->uiIntraPeriod = av->gop_size;
#if OPENH264_VER_AT_LEAST(1, 4)
    param->eSpsPpsIdStrategy = CONSTANT_ID;
#else
    param->bEnableSpsPpsIdAddition = 0;
#endif
    param->bPrefixNalAddingCtrl = 0;
    param->iLoopFilterDisableIdc = !s->loopfilter;
    param->iMultipleThreadIdc = av->thread_count;

    if (!vive_oh_profile(h,s->profile,av->profile,s->coder,OPENH264_VER_AT_LEAST(1,8),
                         AV_PROFILE_UNKNOWN,AV_PROFILE_H264_HIGH,AV_PROFILE_H264_MAIN,
                         AV_PROFILE_H264_CONSTRAINED_BASELINE,&profile,&entropy))
        return false;
    s->profile = profile;
    param->iEntropyCodingModeFlag = entropy;
    layer->iVideoWidth = av->width;
    layer->iVideoHeight = av->height;
    layer->fFrameRate = param->fMaxFrameRate;
    layer->iSpatialBitrate = param->iTargetBitrate;
    layer->iMaxSpatialBitrate = param->iMaxBitrate;
    layer->uiProfileIdc = profile;
#if OPENH264_VER_AT_LEAST(1, 7)
    AVRational sar = av->sample_aspect_ratio;
    layer->bAspectRatioPresent = sar.num && sar.den;
    if (layer->bAspectRatioPresent) {
        uint64_t id;
        av_reduce(&sar.num,&sar.den,sar.num,sar.den,65535);
        if (!vive_oh_aspect_id(sar.num,sar.den,&id))
            return false;
        layer->eAspectRatio = id;
        if (id == ASP_EXT_SAR) {
            layer->sAspectRatioExtWidth = sar.num;
            layer->sAspectRatioExtHeight = sar.den;
        }
    }
#endif
    if (!vive_oh_slices(h,av->slices,s->max_nal_size,s->slice_mode,SM_FIXEDSLCNUM_SLICE,
                        SM_SIZELIMITED_SLICE,AVERROR(EINVAL),rc,&mode))
        return false;
    if (*rc) return true;
    s->slice_mode = mode;
    if (s->max_nal_size)
        param->uiMaxNalSize = s->max_nal_size;
#if OPENH264_VER_AT_LEAST(1, 6)
    layer->sSliceArgument.uiSliceMode = mode;
    layer->sSliceArgument.uiSliceNum = av->slices;
    if (s->max_nal_size)
        layer->sSliceArgument.uiSliceSizeConstraint = s->max_nal_size;

    uint64_t full, described, signal;
    if (!vive_oh_signal(av->color_range,av->pix_fmt==AV_PIX_FMT_YUVJ420P,av->colorspace,
                        av->color_primaries,av->color_trc,layer->bFullRange,
                        layer->bColorDescriptionPresent,&full,&described,&signal))
        return false;
    layer->uiVideoFormat = VF_UNDEF;
    layer->bFullRange = full;
    layer->bColorDescriptionPresent = described;
    layer->bVideoSignalTypePresent = signal;
    if (av->colorspace != AVCOL_SPC_UNSPECIFIED) layer->uiColorMatrix = av->colorspace;
    if (av->color_primaries != AVCOL_PRI_UNSPECIFIED) layer->uiColorPrimaries = av->color_primaries;
    if (av->color_trc != AVCOL_TRC_UNSPECIFIED) layer->uiTransferCharacteristics = av->color_trc;
#else
    layer->sSliceCfg.uiSliceMode = mode;
    layer->sSliceCfg.sSliceArgument.uiSliceNum = av->slices;
    if (s->max_nal_size)
        layer->sSliceCfg.sSliceArgument.uiSliceSizeConstraint = s->max_nal_size;
#endif
    return true;
}

bool ff_ohe_initialize(uint64_t h, uint64_t *rc)
{
    ISVCEncoder *e = job(h)->state->encoder;
    *rc = (*e)->InitializeExt(e, job(h)->config);
    return true;
}

bool ff_ohe_parameters(uint64_t h)
{
    ISVCEncoder *e = job(h)->state->encoder;
    (*e)->EncodeParameterSets(e,job(h)->bits);
    return true;
}

bool ff_ohe_nal_count(uint64_t h, uint64_t layer, uint64_t *n)
{
    *n = job(h)->bits->sLayerInfo[layer].iNalCount;
    return true;
}

bool ff_ohe_layer_bytes(uint64_t h, uint64_t layer, uint64_t *size)
{
    SLayerBSInfo *info = &job(h)->bits->sLayerInfo[layer];
    if (!vive_oh_payload((const uint8_t *)info->pNalLengthInByte, (size_t)info->iNalCount*sizeof(int),
                         HAVE_BIGENDIAN,size))
        return false;
    job(h)->lengths[layer] = *size;
    return true;
}

bool ff_ohe_extra(uint64_t h, uint64_t size, uint64_t *ok)
{
    AVCodecContext *av = job(h)->ctx;
    av->extradata = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    *ok = !!av->extradata;
    if (*ok) {
        av->extradata_size = size;
        memcpy(av->extradata, job(h)->bits->sLayerInfo[0].pBsBuf, size);
    }
    return true;
}

bool ff_ohe_cpb(uint64_t h, uint64_t *ok)
{
    AVCPBProperties *p = ff_encode_add_cpb_side_data(job(h)->ctx);
    *ok = !!p;
    if (p) {
        p->max_bitrate = job(h)->config->iMaxBitrate;
        p->avg_bitrate = job(h)->config->iTargetBitrate;
    }
    return true;
}

bool ff_ohe_destroy(uint64_t h) { WelsDestroySVCEncoder(job(h)->state->encoder); return true; }
bool ff_ohe_count_skip(uint64_t h) { job(h)->state->skipped++; return true; }
bool ff_ohe_force(uint64_t h)
{
    ISVCEncoder *e = job(h)->state->encoder;
    (*e)->ForceIntraFrame(e, true);
    return true;
}

bool ff_ohe_encode(uint64_t h, uint64_t *rc, uint64_t *layers, uint64_t *skip, uint64_t *idr)
{
    EncoderJob *j = job(h);
    ISVCEncoder *e = j->state->encoder;
    SSourcePicture src = { .iColorFormat=videoFormatI420, .iPicWidth=j->ctx->width, .iPicHeight=j->ctx->height };
    for (int p=0; p<3; p++) {
        src.iStride[p] = j->frame->linesize[p];
        src.pData[p] = j->frame->data[p];
    }
    *rc = (*e)->EncodeFrame(e,&src,j->bits);
    *layers = j->bits->iLayerNum;
    *skip = j->bits->eFrameType == videoFrameTypeSkip;
    *idr = j->bits->eFrameType == videoFrameTypeIDR;
    return true;
}

bool ff_ohe_buffer(uint64_t h, uint64_t size, uint64_t *rc)
{
    *rc = ff_get_encode_buffer(job(h)->ctx,job(h)->pkt,size,0);
    return true;
}

bool ff_ohe_copy_layer(uint64_t h, uint64_t layer, uint64_t offset, uint64_t *size)
{
    EncoderJob *j = job(h);
    *size = j->lengths[layer];
    memcpy(j->pkt->data + offset, j->bits->sLayerInfo[layer].pBsBuf, *size);
    return true;
}

bool ff_ohe_publish(uint64_t h, uint64_t key)
{
    EncoderJob *j = job(h);
    j->pkt->pts = j->frame->pts;
    if (key) j->pkt->flags |= AV_PKT_FLAG_KEY;
    *j->got = 1;
    return true;
}

static av_cold int svc_encode_close(AVCodecContext *av)
{
    EncoderJob j = { .ctx=av, .state=av->priv_data };
    return vive_oh_encoder_close((uintptr_t)&j,!!j.state->encoder,j.state->skipped) ? 0 : AVERROR_BUG;
}

static av_cold int svc_encode_init(AVCodecContext *av)
{
    SFrameBSInfo bits = {0};
    SEncParamExt param = {0};
    EncoderJob j = { .ctx=av, .state=av->priv_data, .bits=&bits, .config=&param };
    uint64_t rc;
    return vive_oh_encoder_open((uintptr_t)&j, !!(av->flags & AV_CODEC_FLAG_GLOBAL_HEADER),
                                AVERROR_UNKNOWN, AVERROR(ENOMEM), &rc) ? (int)rc : AVERROR_BUG;
}

static int svc_encode_frame(AVCodecContext *av, AVPacket *pkt, const AVFrame *frame, int *got)
{
    SFrameBSInfo bits = {0};
    EncoderJob j = { .ctx=av, .state=av->priv_data, .bits=&bits, .frame=frame, .pkt=pkt, .got=got };
    uint64_t rc;
    return vive_oh_encoder_frame((uintptr_t)&j,!!(av->flags & AV_CODEC_FLAG_GLOBAL_HEADER),
                                 frame->pict_type==AV_PICTURE_TYPE_I,AVERROR_UNKNOWN,&rc) ? (int)rc : AVERROR_BUG;
}
