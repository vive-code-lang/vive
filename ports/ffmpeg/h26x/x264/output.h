/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_x264.h"
typedef struct VXOutput {
    AVCodecContext *av;
    X264Context *x;
    const AVFrame *frame;
    AVPacket *packet;
    int *got;
    x264_picture_t *in, out;
    x264_nal_t *nal;
    int count;
    int64_t sse[3];
} VXOutput;

bool ff_vxo_prepare(uint64_t ref, uint64_t *rc)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    *rc = (int64_t)setup_frame(job->av, job->frame, &job->in);
    return true;
}

bool ff_vxo_encode(uint64_t ref, uint64_t *rc, uint64_t *count)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    *rc = (int64_t)x264_encoder_encode(job->x->enc, &job->nal, &job->count, job->in, &job->out);
    *count = job->count;
    return true;
}

bool ff_vxo_recon_format(uint64_t ref, uint64_t *format, uint64_t *count)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    AVFrame *picture = job->av->internal->recon_frame;
    av_frame_unref(picture);
    picture->format = csp_to_pixfmt(job->out.img.i_csp);
    *format = (int64_t)picture->format;
    *count = job->out.img.i_plane;
    return true;
}

bool ff_vxo_recon_shape(uint64_t ref)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    AVFrame *picture = job->av->internal->recon_frame;
    picture->width = job->av->width;
    picture->height = job->av->height;
    return true;
}

bool ff_vxo_recon_plane(uint64_t ref, uint64_t i)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    AVFrame *picture = job->av->internal->recon_frame;
    picture->data[i] = job->out.img.plane[i];
    picture->linesize[i] = job->out.img.i_stride[i];
    return true;
}

bool ff_vxo_recon_writable(uint64_t ref, uint64_t *rc)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    *rc = (int64_t)av_frame_make_writable(job->av->internal->recon_frame);
    return true;
}

bool ff_vxo_recon_clear(uint64_t ref)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    av_frame_unref(job->av->internal->recon_frame);
    return true;
}

bool ff_vxo_packed(uint64_t ref, uint64_t *rc)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    *rc = (int64_t)encode_nals(job->av, job->packet, job->nal, job->count);
    return true;
}

bool ff_vxo_delayed(uint64_t ref, uint64_t *count)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    *count = x264_encoder_delayed_frames(job->x->enc);
    return true;
}

bool ff_vxo_stamp(uint64_t ref, uint64_t *ptr, uint64_t *base, uint64_t *bytes)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    job->packet->pts = job->out.i_pts;
    job->packet->dts = job->out.i_dts;
    *ptr = (uintptr_t)job->out.opaque;
    *base = (uintptr_t)job->x->reordered_opaque;
    *bytes = (size_t)job->x->nb_reordered_opaque * sizeof(X264Opaque);
    return true;
}

bool ff_vxo_duration(uint64_t ref, uint64_t *clock)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    const X264Opaque *opaque = job->out.opaque;
    job->packet->duration = opaque->duration;
    *clock = opaque->wallclock;
    return true;
}

bool ff_vxo_transfer(uint64_t ref)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    X264Opaque *opaque = job->out.opaque;
    job->packet->opaque = opaque->frame_opaque;
    job->packet->opaque_ref = opaque->frame_opaque_ref;
    opaque->frame_opaque_ref = NULL;
    return true;
}

bool ff_vxo_release(uint64_t ref)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    opaque_uninit(job->out.opaque);
    return true;
}

bool ff_vxo_type(uint64_t ref, uint64_t *kind)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    *kind = job->out.i_type;
    return true;
}

bool ff_vxo_key(uint64_t ref)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    job->packet->flags |= AV_PKT_FLAG_KEY * job->out.b_keyframe;
    return true;
}

bool ff_vxo_stats_shape(uint64_t ref, uint64_t *count, uint64_t *w, uint64_t *h, uint64_t *cw, uint64_t *ch)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(job->av->pix_fmt);
    *count = d->nb_components; *cw = d->log2_chroma_w; *ch = d->log2_chroma_h;
    *w = job->av->width; *h = job->av->height;
    return true;
}

bool ff_vxo_stats_plane(uint64_t ref, uint64_t i, uint64_t scale, uint64_t w, uint64_t h)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(job->av->pix_fmt);
    double psnr = job->out.prop.f_psnr[i];
    uint64_t bits, squared_error;
    memcpy(&bits, &psnr, sizeof(bits));
    av_assert0(vive_x264_sse(bits, d->comp[i].depth, w, h, scale, &squared_error));
    job->sse[i] = (int64_t)squared_error;
    return true;
}

bool ff_vxo_stats(uint64_t ref, uint64_t count, uint64_t type)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    ff_encode_add_stats_side_data(job->packet, (job->out.i_qpplus1 - 1) * FF_QP2LAMBDA,
                                  count ? job->sse : NULL, count, type);
    return true;
}

bool ff_vxo_prft(uint64_t ref, uint64_t wallclock)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    ff_side_data_set_prft(job->packet, wallclock);
    return true;
}

bool ff_vxo_got(uint64_t ref, uint64_t n)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    *job->got = n;
    return true;
}

bool ff_vxo_opaque_count(uint64_t ref, uint64_t *n)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    *n = job->x->nb_reordered_opaque;
    return true;
}

bool ff_vxo_clear_opaque(uint64_t ref, uint64_t i)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    opaque_uninit(&job->x->reordered_opaque[i]);
    return true;
}

bool ff_vxo_saved_size(uint64_t ref, uint64_t *n)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    *n = (int64_t)job->x->sei_size;
    return true;
}

bool ff_vxo_set_saved_size(uint64_t ref, uint64_t n)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    job->x->sei_size = (int32_t)n;
    return true;
}

bool ff_vxo_free_sei(uint64_t ref)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    av_freep(&job->x->sei);
    return true;
}

bool ff_vxo_free_opaque(uint64_t ref)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    av_freep(&job->x->reordered_opaque);
    return true;
}

bool ff_vxo_clean_params(uint64_t ref)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    #if X264_BUILD >= 161
    x264_param_cleanup(&job->x->params);
    #endif
    return true;
}

bool ff_vxo_open(uint64_t ref, uint64_t *exists)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    *exists = job->x->enc != NULL;
    return true;
}

bool ff_vxo_close(uint64_t ref)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    x264_encoder_close(job->x->enc);
    job->x->enc = NULL;
    return true;
}

bool ff_vxo_warning(uint64_t ref, uint64_t reason)
{
    VXOutput *job = (VXOutput *)(uintptr_t)ref;
    switch (reason) {
    case 0:
        av_log(job->av, AV_LOG_ERROR, "Unhandled reconstructed frame colorspace: %d\n", job->out.img.i_csp);
        break;
    case 1:
        av_log(job->av, AV_LOG_ERROR, "Unexpected opaque pointer; this is a bug, please report it.\n");
        break;
    case 2:
        av_log(job->av, AV_LOG_ERROR, "Unknown picture type encountered.\n");
        break;
    }
    return true;
}

static int X264_frame(AVCodecContext *av, AVPacket *pkt, const AVFrame *frame, int *got)
{
    VXOutput job = { .av = av, .x = av->priv_data, .frame = frame, .packet = pkt, .got = got };
    uint64_t code;
    av_assert0(vive_x264_encoded((uintptr_t)&job, frame != NULL, !!(av->flags & AV_CODEC_FLAG_RECON_FRAME),
                                !!(av->flags & AV_CODEC_FLAG_COPY_OPAQUE), !!(av->flags & AV_CODEC_FLAG_PSNR),
                                (int64_t)AVERROR_EXTERNAL, (int64_t)AVERROR(ENOSYS), &code));
    return (int32_t)code;
}
static void X264_flush(AVCodecContext *av)
{
    VXOutput job = { .av = av, .x = av->priv_data };
    av_assert0(vive_x264_flush((uintptr_t)&job));
}
static av_cold int X264_close(AVCodecContext *av)
{
    VXOutput job = { .av = av, .x = av->priv_data };
    uint64_t code;
    av_assert0(vive_x264_close((uintptr_t)&job, X264_BUILD >= 161, &code));
    return (int32_t)code;
}
