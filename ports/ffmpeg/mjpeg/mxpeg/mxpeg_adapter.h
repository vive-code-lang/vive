/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mxpeg_vive.h"
#include "mxpeg_keys.h"

typedef struct ViveMXJob {
    AVCodecContext *ctx;
    MXpegDecodeContext *s;
    AVFrame *out;
    int *got;
    const uint8_t *bytes;
} ViveMXJob;

static ViveMXJob *mxjob(uint64_t job)
{
    return (void *)(uintptr_t)job;
}

bool ff_vive_mxp_get(uint64_t job, uint64_t key, uint64_t *out)
{
    ViveMXJob *p = mxjob(job);
    MXpegDecodeContext *s = p->s;
    switch ((enum ViveMxpegState)key) {
    case MXPEG_STATE_GOT_SOF:       *out = s->got_sof_data; break;
    case MXPEG_STATE_GOT_MASK:      *out = s->got_mxm_bitmask; break;
    case MXPEG_STATE_COMPLETE:      *out = s->has_complete_frame; break;
    case MXPEG_STATE_MASK_SIZE:     *out = s->bitmask_size; break;
    case MXPEG_STATE_MB_WIDTH:      *out = s->mb_width; break;
    case MXPEG_STATE_MB_HEIGHT:     *out = s->mb_height; break;
    case MXPEG_STATE_PICTURE_INDEX: *out = s->picture_index; break;
    case MXPEG_STATE_PICTURE:       *out = s->jpg.got_picture; break;
    case MXPEG_STATE_FIRST:         *out = s->jpg.first_picture; break;
    case MXPEG_STATE_INTERLACED:    *out = s->jpg.interlaced; break;
    case MXPEG_STATE_WIDTH:         *out = s->jpg.width; break;
    case MXPEG_STATE_HEIGHT:        *out = s->jpg.height; break;
    case MXPEG_STATE_EXPLODE:       *out = !!(p->ctx->err_recognition & AV_EF_EXPLODE); break;
    case MXPEG_STATE_DISCARD:       *out = p->ctx->skip_frame == AVDISCARD_ALL; break;
    }
    return true;
}

bool ff_vive_mxp_put(uint64_t job, uint64_t key, uint64_t value)
{
    MXpegDecodeContext *s = mxjob(job)->s;
    switch ((enum ViveMxpegState)key) {
    case MXPEG_STATE_GOT_SOF:       s->got_sof_data = value; break;
    case MXPEG_STATE_GOT_MASK:      s->got_mxm_bitmask = value; break;
    case MXPEG_STATE_COMPLETE:      s->has_complete_frame = value; break;
    case MXPEG_STATE_MASK_SIZE:     s->bitmask_size = value; break;
    case MXPEG_STATE_MB_WIDTH:      s->mb_width = value; break;
    case MXPEG_STATE_MB_HEIGHT:     s->mb_height = value; break;
    case MXPEG_STATE_PICTURE_INDEX: s->picture_index = value; break;
    case MXPEG_STATE_PICTURE:       s->jpg.got_picture = value; break;
    default: return false;
    }
    return true;
}

bool ff_vive_mxp_dsp(uint64_t job)
{
#if !CONFIG_LIBVIVE_MJPEG_DCT_SCAN
    ViveMXJob *p = mxjob(job);
    HpelDSPContext hdsp;
    ff_hpeldsp_init(&hdsp, p->ctx->flags);
    p->s->jpg.copy_block = hdsp.put_pixels_tab[1][0];
#endif
    return true;
}

bool ff_vive_mxp_new_frame(uint64_t job, uint64_t i, uint64_t *ok)
{
    AVFrame **frame = &mxjob(job)->s->picture[i];
    *frame = av_frame_alloc();
    *ok = !!*frame;
    return true;
}

bool ff_vive_mxp_free_frame(uint64_t job, uint64_t i)
{
    av_frame_free(&mxjob(job)->s->picture[i]);
    return true;
}

bool ff_vive_mxp_select(uint64_t job, uint64_t i)
{
    MXpegDecodeContext *s = mxjob(job)->s;
    s->jpg.picture_ptr = s->picture[i];
    return true;
}

bool ff_vive_mxp_open_jpeg(uint64_t job, uint64_t *rc)
{
    *rc = (int64_t)ff_mjpeg_decode_init(mxjob(job)->ctx);
    return true;
}

bool ff_vive_mxp_close_jpeg(uint64_t job)
{
    ff_mjpeg_decode_end(mxjob(job)->ctx);
    return true;
}

static uint8_t **mxpeg_mask_ptr(MXpegDecodeContext *s, uint64_t completion)
{
    return completion ? &s->completion_bitmask : &s->mxm_bitmask;
}

bool ff_vive_mxp_free_mask(uint64_t job, uint64_t which)
{
    av_freep(mxpeg_mask_ptr(mxjob(job)->s, which));
    return true;
}

bool ff_vive_mxp_new_mask(uint64_t job, uint64_t which, uint64_t size, uint64_t *ok)
{
    uint8_t **mask = mxpeg_mask_ptr(mxjob(job)->s, which);
    *mask = which ? av_mallocz(size) : av_malloc(size);
    *ok = !!*mask;
    return true;
}

bool ff_vive_mxp_update_mask(uint64_t job, uint64_t at, uint64_t n, uint64_t old, uint64_t *complete)
{
    ViveMXJob *p = mxjob(job);
    return vive_mxpeg_accumulate(p->bytes + at, n, p->s->mxm_bitmask, n,
                                 p->s->completion_bitmask, n, old, complete);
}

bool ff_vive_mxp_note(uint64_t job, uint64_t index)
{
    static const struct { int level; const char *text; } notes[] = {
        [MXPEG_EVENT_SHORT_MASK] = { AV_LOG_ERROR, "MXM bitmask is not complete" },
        [MXPEG_EVENT_ALLOC_MASK] = { AV_LOG_ERROR, "MXM bitmask memory allocation error" },
        [MXPEG_EVENT_ALLOC_COMPLETION] = { AV_LOG_ERROR, "Completion bitmask memory allocation error" },
        [MXPEG_EVENT_SIZE_MISMATCH] = { AV_LOG_ERROR, "Picture dimensions stored in SOF and MXM mismatch" },
        [MXPEG_EVENT_PLANE_MISMATCH] = { AV_LOG_ERROR, "Dimensions of current and reference picture mismatch" },
        [MXPEG_EVENT_FRAME_MISMATCH] = { AV_LOG_ERROR, "Reference mismatching" },
        [MXPEG_EVENT_QUANT_ERROR] = { AV_LOG_ERROR, "quantization table decode error" },
        [MXPEG_EVENT_HUFFMAN_ERROR] = { AV_LOG_ERROR, "huffman table decode error" },
        [MXPEG_EVENT_MULTIPLE_SOF] = { AV_LOG_ERROR, "Multiple SOF in a frame" },
        [MXPEG_EVENT_SOF_ERROR] = { AV_LOG_ERROR, "SOF data decode error" },
        [MXPEG_EVENT_INTERLACED] = { AV_LOG_ERROR, "Interlaced mode not supported in MxPEG" },
        [MXPEG_EVENT_MISSING_SOF] = { AV_LOG_WARNING, "Can not process SOS without SOF data, skipping" },
        [MXPEG_EVENT_FIRST_NO_SOF] = { AV_LOG_WARNING, "First picture has no SOF, skipping" },
        [MXPEG_EVENT_MISSING_MASK] = { AV_LOG_WARNING, "Non-key frame has no MXM, skipping" },
    };
    av_log(mxjob(job)->ctx, notes[index].level, "%s\n", notes[index].text);
    return true;
}

bool ff_vive_mxp_bind(uint64_t job, uint64_t at, uint64_t size)
{
    ViveMXJob *p = mxjob(job);
    bytestream2_init(&p->s->jpg.gB, p->bytes + at, size);
    return true;
}

bool ff_vive_mxp_skip(uint64_t job, uint64_t bytes)
{
    bytestream2_skipu(&mxjob(job)->s->jpg.gB, bytes);
    return true;
}

bool ff_vive_mxp_tell(uint64_t job, uint64_t *used)
{
    *used = bytestream2_tell(&mxjob(job)->s->jpg.gB);
    return true;
}

bool ff_vive_mxp_marker(uint64_t job, uint64_t code, uint64_t *status)
{
    MJpegDecodeContext *jpg = &mxjob(job)->s->jpg;
    switch (code) {
    case DQT: *status = (int64_t)ff_mjpeg_decode_dqt(jpg); break;
    case DHT: *status = (int64_t)ff_mjpeg_decode_dht(jpg); break;
    case SOF0: *status = (int64_t)ff_mjpeg_decode_sof(jpg); break;
    case SOS: *status = (int64_t)ff_mjpeg_decode_sos(jpg); break;
    default: return false;
    }
    return true;
}

static AVFrame *mxpeg_selected_frame(MXpegDecodeContext *s, uint64_t ref)
{
    return ref ? s->picture[s->picture_index ^ 1] : s->jpg.picture_ptr;
}

bool ff_vive_mxp_shape(uint64_t job, uint64_t ref, uint64_t *w, uint64_t *h, uint64_t *fmt, uint64_t *data)
{
    AVFrame *f = mxpeg_selected_frame(mxjob(job)->s, ref);
    *w = f->width; *h = f->height; *fmt = f->format; *data = !!f->data[0];
    return true;
}

bool ff_vive_mxp_plane(uint64_t job, uint64_t ref, uint64_t i, uint64_t *data, uint64_t *stride)
{
    AVFrame *f = mxpeg_selected_frame(mxjob(job)->s, ref);
    *data = !!f->data[i]; *stride = f->linesize[i];
    return true;
}

bool ff_vive_mxp_buffer(uint64_t job, uint64_t ref, uint64_t *rc)
{
    ViveMXJob *p = mxjob(job);
    AVFrame *f = mxpeg_selected_frame(p->s, ref);
    if (!ref)
        av_frame_unref(f);
    *rc = (int64_t)ff_get_buffer(p->ctx, f, AV_GET_BUFFER_FLAG_REF);
    return true;
}

bool ff_vive_mxp_mark_frame(uint64_t job, uint64_t key)
{
    AVFrame *f = mxjob(job)->s->jpg.picture_ptr;
    f->pict_type = key ? AV_PICTURE_TYPE_I : AV_PICTURE_TYPE_P;
    if (key)
        f->flags |= AV_FRAME_FLAG_KEY;
    else
        f->flags &= ~AV_FRAME_FLAG_KEY;
    return true;
}

bool ff_vive_mxp_reference(uint64_t job, uint64_t mask)
{
    MXpegDecodeContext *s = mxjob(job)->s;
    if (mask) {
        s->jpg.mb_bitmask = s->mxm_bitmask;
        s->jpg.mb_bitmask_size = s->bitmask_size;
        s->jpg.reference = mxpeg_selected_frame(s, 1);
    } else {
        s->jpg.mb_bitmask = NULL;
        s->jpg.reference = NULL;
    }
    return true;
}

bool ff_vive_mxp_frame_ref(uint64_t job, uint64_t *rc)
{
    ViveMXJob *p = mxjob(job);
    *rc = (int64_t)av_frame_ref(p->out, p->s->jpg.picture_ptr);
    return true;
}

bool ff_vive_mxp_output(uint64_t job, uint64_t yes)
{
    *mxjob(job)->got = yes;
    return true;
}

static av_cold int mxpeg_decode_init(AVCodecContext *ctx)
{
    ViveMXJob job = { .ctx = ctx, .s = ctx->priv_data };
    uint64_t rc;
    return vive_mxpeg_init((uintptr_t)&job, (int64_t)AVERROR(ENOMEM), &rc) ? (int)rc : AVERROR_INVALIDDATA;
}

static av_cold int mxpeg_decode_end(AVCodecContext *ctx)
{
    ViveMXJob job = { .ctx = ctx, .s = ctx->priv_data };
    return vive_mxpeg_close((uintptr_t)&job) ? 0 : AVERROR_INVALIDDATA;
}

static int mxpeg_decode_frame(AVCodecContext *ctx, AVFrame *out, int *got, AVPacket *packet)
{
    ViveMXJob job = { ctx, ctx->priv_data, out, got, packet->data };
    uint64_t rc;
    return vive_mxpeg_frame(packet->data, packet->size, (uintptr_t)&job, (int64_t)AVERROR_INVALIDDATA,
                            (int64_t)AVERROR(EINVAL), (int64_t)AVERROR(ENOMEM),
                            (int64_t)AVERROR_PATCHWELCOME, &rc) ? (int)rc : AVERROR_INVALIDDATA;
}
