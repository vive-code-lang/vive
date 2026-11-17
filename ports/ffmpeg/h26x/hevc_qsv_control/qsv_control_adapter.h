/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_qsv_control.h>

typedef struct ViveQSVFrame {
    AVCodecContext *avctx;
    const AVFrame *frame;
    mfxEncodeCtrl *ctrl;
    const AVMasteringDisplayMetadata *md;
    mfxExtMasteringDisplayColourVolume *master;
} ViveQSVFrame;

static ViveQSVFrame *qhc_frame(uint64_t job) { return (ViveQSVFrame *)(uintptr_t)job; }
static AVCodecContext *qhc_context(uint64_t job) { return (AVCodecContext *)(uintptr_t)job; }
static QSVEncContext *qhc_encoder(AVCodecContext *ctx) { return &((QSVHEVCEncContext *)ctx->priv_data)->qsv; }

bool ff_vive_qhc_version(uint64_t job, uint64_t *major, uint64_t *minor)
{
    mfxVersion v = qhc_encoder(qhc_frame(job)->avctx)->ver;
    *major = v.Major;
    *minor = v.Minor;
    return true;
}

bool ff_vive_qhc_mastering(uint64_t job, uint64_t *exists, uint64_t *primaries, uint64_t *luminance)
{
    ViveQSVFrame *f = qhc_frame(job);
    const AVFrameSideData *sd = av_frame_get_side_data(f->frame, AV_FRAME_DATA_MASTERING_DISPLAY_METADATA);
    f->md = sd ? (const AVMasteringDisplayMetadata *)sd->data : NULL;
    *exists = f->md != NULL;
    *primaries = *exists && f->md->has_primaries;
    *luminance = *exists && f->md->has_luminance;
    return true;
}

bool ff_vive_qhc_new_master(uint64_t job, uint64_t *ok)
{
    ViveQSVFrame *f = qhc_frame(job);
    f->master = av_mallocz(sizeof(*f->master));
    *ok = f->master != NULL;
    if (f->master) {
        f->master->Header.BufferId = MFX_EXTBUFF_MASTERING_DISPLAY_COLOUR_VOLUME;
        f->master->Header.BufferSz = sizeof(*f->master);
    }
    return true;
}

bool ff_vive_qhc_coordinates(uint64_t job, uint64_t index,
                             uint64_t *xn, uint64_t *xd, uint64_t *yn, uint64_t *yd)
{
    const AVMasteringDisplayMetadata *md = qhc_frame(job)->md;
    const AVRational *pair = index == 3 ? md->white_point : md->display_primaries[index];
    *xn = (int64_t)pair[0].num;
    *xd = (int64_t)pair[0].den;
    *yn = (int64_t)pair[1].num;
    *yd = (int64_t)pair[1].den;
    return true;
}

bool ff_vive_qhc_store_coordinates(uint64_t job, uint64_t index, uint64_t x, uint64_t y)
{
    mfxExtMasteringDisplayColourVolume *m = qhc_frame(job)->master;
    if (index == 3) {
        m->WhitePointX = x;
        m->WhitePointY = y;
    } else {
        m->DisplayPrimariesX[index] = x;
        m->DisplayPrimariesY[index] = y;
    }
    return true;
}

bool ff_vive_qhc_luminance(uint64_t job, uint64_t *hn, uint64_t *hd, uint64_t *ln, uint64_t *ld)
{
    const AVMasteringDisplayMetadata *md = qhc_frame(job)->md;
    *hn = (int64_t)md->max_luminance.num;
    *hd = (int64_t)md->max_luminance.den;
    *ln = (int64_t)md->min_luminance.num;
    *ld = (int64_t)md->min_luminance.den;
    return true;
}

bool ff_vive_qhc_append_master(uint64_t job, uint64_t maximum, uint64_t minimum)
{
    ViveQSVFrame *f = qhc_frame(job);
    f->master->MaxDisplayMasteringLuminance = maximum;
    f->master->MinDisplayMasteringLuminance = minimum;
    f->ctrl->ExtParam[f->ctrl->NumExtParam++] = (mfxExtBuffer *)f->master;
    f->master = NULL;
    return true;
}

bool ff_vive_qhc_light(uint64_t job, uint64_t *exists, uint64_t *cll, uint64_t *fall)
{
    const AVFrameSideData *sd = av_frame_get_side_data(qhc_frame(job)->frame, AV_FRAME_DATA_CONTENT_LIGHT_LEVEL);
    const AVContentLightMetadata *light = sd ? (const AVContentLightMetadata *)sd->data : NULL;
    *exists = light != NULL;
    *cll = light ? light->MaxCLL : 0;
    *fall = light ? light->MaxFALL : 0;
    return true;
}

bool ff_vive_qhc_append_light(uint64_t job, uint64_t cll, uint64_t fall, uint64_t *ok)
{
    mfxEncodeCtrl *ctrl = qhc_frame(job)->ctrl;
    mfxExtContentLightLevelInfo *light = av_mallocz(sizeof(*light));
    *ok = light != NULL;
    if (light) {
        light->Header.BufferId = MFX_EXTBUFF_CONTENT_LIGHT_LEVEL_INFO;
        light->Header.BufferSz = sizeof(*light);
        light->MaxContentLightLevel = cll;
        light->MaxPicAverageLightLevel = fall;
        ctrl->ExtParam[ctrl->NumExtParam++] = (mfxExtBuffer *)light;
    }
    return true;
}

static int qsv_hevc_set_encode_ctrl(AVCodecContext *avctx, const AVFrame *frame, mfxEncodeCtrl *ctrl)
{
    ViveQSVFrame f = { .avctx = avctx, .frame = frame, .ctrl = ctrl };
    uint64_t nomem;
    if (!vive_hevc_qsv_frame_control((uintptr_t)&f, frame != NULL, sizeof(long) == 8, &nomem)) {
        av_free(f.master);
        return AVERROR_INVALIDDATA;
    }
    return nomem ? AVERROR(ENOMEM) : 0;
}

bool ff_vive_qhc_plugin_list(uint64_t job, uint64_t *nonempty)
{
    *nonempty = qhc_encoder(qhc_context(job))->load_plugins[0] != 0;
    return true;
}

bool ff_vive_qhc_warn_conflict(uint64_t job)
{
    av_log(qhc_context(job), AV_LOG_WARNING,
           "load_plugins is not empty, but load_plugin is not set to 'none'."
           "The load_plugin value will be ignored.\n");
    return true;
}

static bool qhc_set_uid(uint64_t job, const char *uid, uint64_t *ok)
{
    QSVEncContext *q = qhc_encoder(qhc_context(job));
    av_freep(&q->load_plugins);
    q->load_plugins = av_strdup(uid);
    *ok = q->load_plugins != NULL;
    return true;
}

bool ff_vive_qhc_software_plugin(uint64_t job, uint64_t *ok)
{
    return qhc_set_uid(job, "2fca99749fdb49aeb121a5b63ef568f7", ok);
}

bool ff_vive_qhc_hardware_plugin(uint64_t job, uint64_t *ok)
{
    return qhc_set_uid(job, "6fadc791a0c2eb479ab6dcd5ea9da347", ok);
}

bool ff_vive_qhc_controls(uint64_t job, uint64_t interval)
{
    QSVEncContext *q = qhc_encoder(qhc_context(job));
    q->idr_interval = (int32_t)interval;
    q->set_encode_ctrl_cb = qsv_hevc_set_encode_ctrl;
    return true;
}

bool ff_vive_qhc_open(uint64_t job, uint64_t *code)
{
    AVCodecContext *ctx = qhc_context(job);
    *code = (uint32_t)ff_qsv_enc_init(ctx, qhc_encoder(ctx));
    return true;
}

bool ff_vive_qhc_has_vps(uint64_t job, uint64_t *found)
{
    *found = qhc_encoder(qhc_context(job))->hevc_vps != 0;
    return true;
}

bool ff_vive_qhc_reconstruct(uint64_t job, uint64_t *code)
{
    AVCodecContext *ctx = qhc_context(job);
    *code = (uint32_t)generate_fake_vps(qhc_encoder(ctx), ctx);
    return true;
}

bool ff_vive_qhc_close(uint64_t job)
{
    AVCodecContext *ctx = qhc_context(job);
    ff_qsv_enc_close(ctx, qhc_encoder(ctx));
    return true;
}

static av_cold int qsv_enc_init(AVCodecContext *avctx)
{
    QSVHEVCEncContext *q = avctx->priv_data;
    uint64_t code;
    if (!vive_hevc_qsv_open((uintptr_t)avctx, q->load_plugin, (uint32_t)q->qsv.idr_interval,
                            (uint32_t)AVERROR(ENOMEM), &code))
        return AVERROR_INVALIDDATA;
    return (int32_t)code;
}
