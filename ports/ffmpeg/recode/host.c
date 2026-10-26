/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "host.h"
#include "../encode/native.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <libavcodec/avcodec.h>

bool vt_receive(uint64_t decoder, uint64_t frame, uint64_t *why);
bool ve_send(uint64_t encoder, uint64_t frame, uint64_t *why);
#ifdef VIVE_PARALLEL_RECODE
#include "parallel.h"
#else
bool vive_recode_mpeg4(uint64_t limit, uint64_t *frames, uint64_t *packets);
#endif

#ifdef VIVE_TRANSCODE_TESTS
void vt_start_test_probes(void);
#endif

int vr_run_command(const char *input, const char *output, bool overwrite, bool xerror,
                   int threads, uint64_t limit, bool hflip, bool audio)
{
#ifdef VIVE_TRANSCODE_TESTS
    vt_start_test_probes();
#endif
#ifdef VIVE_PARALLEL_RECODE
    VeJob *job = audio ? vp_audio_job : hflip ? vp_hflip_job : vp_job;
#else
    (void)hflip;
    (void)audio;
    VeJob *job = vive_recode_mpeg4;
#endif
    return ve_run_job(input, output, overwrite, xerror, threads, limit, job,
                      "invalid MPEG-4 recode profile or codec state");
}

bool vr_input_open(uint64_t *out)
{
    AVFormatContext *ctx;
    const AVInputFormat *mkv = av_find_input_format("matroska");
    if (!mkv) return ve_recode_error("registered Matroska demuxer", AVERROR_DEMUXER_NOT_FOUND);
    if (!ve_open_format_input(&ctx, mkv)) return false;
    *out = (uintptr_t)ctx;
    return true;
}

bool vr_input_close(uint64_t input)
{
    return ve_close_format_input((AVFormatContext *)(uintptr_t)input);
}

bool vr_encoder_open(uint64_t input, uint64_t index, uint64_t *out)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)input;
    if (index >= ctx->nb_streams)
        return ve_recode_error("encoder stream", AVERROR_STREAM_NOT_FOUND);
    const AVStream *s = ctx->streams[index];
    const AVCodecParameters *p = s->codecpar;
    if (av_packet_side_data_get(p->coded_side_data, p->nb_coded_side_data, AV_PKT_DATA_DISPLAYMATRIX) ||
        av_packet_side_data_get(p->coded_side_data, p->nb_coded_side_data, AV_PKT_DATA_FRAME_CROPPING))
        return ve_recode_error("stream display matrix or cropping", AVERROR_INVALIDDATA);
    if (p->codec_id != AV_CODEC_ID_MPEG4 || p->format != AV_PIX_FMT_YUV420P ||
        p->field_order != AV_FIELD_PROGRESSIVE || p->color_range != AVCOL_RANGE_MPEG ||
        p->width <= 0 || p->height <= 0 || s->avg_frame_rate.num <= 0 || s->avg_frame_rate.den <= 0)
        return ve_recode_error("progressive limited-range YUV420P MPEG-4 profile", AVERROR_INVALIDDATA);
    return ve_open_encoder_stream(s, av_inv_q(s->avg_frame_rate), p->chroma_location, out);
}

#ifdef VIVE_RECODE_TESTS
static void trace_frame(const char *site, AVFrame *f, int rc)
{
    if (!getenv("VIVE_RECODE_TRACE")) return;
    flockfile(stderr);
    fprintf(stderr,"VIVE_RECODE_FRAME %s %p %" PRId64 " %" PRId64 " %d %d %d",
            site,(void *)f,f->best_effort_timestamp,f->pts,f->time_base.num,f->time_base.den,rc);
    for (int i = 0; i < 3; ++i) {
        AVBufferRef *ref = av_frame_get_plane_buffer(f,i);
        fprintf(stderr," %p %p",(void *)f->data[i],ref ? (void *)ref->buffer : NULL);
    }
    fputc('\n',stderr);
    funlockfile(stderr);
}
#else
#define trace_frame(site, frame, rc) ((void)0)
#endif

bool vr_receive(uint64_t decoder, uint64_t frame, uint64_t *why)
{
    if (!vt_receive(decoder, frame, why)) return false;
    const AVCodecContext *dec = (const AVCodecContext *)(uintptr_t)decoder;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    if (f->time_base.num <= 0 || f->time_base.den <= 0)
        f->time_base = dec->pkt_timebase;
    trace_frame("decode", f, 0);
    return true;
}

#ifdef VIVE_PARALLEL_RECODE
bool vive_hflip_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

/* The queue transfers the shell, but the decoder can still reference its
   pixel buffers. Commit the new planes only after every checked row succeeds. */
int vr_hflip_picture(AVFrame *src)
{
    AVFrame *dst = av_frame_alloc();
    if (!dst) return AVERROR(ENOMEM);
    dst->format = src->format;
    dst->width = src->width;
    dst->height = src->height;
    int rc = av_frame_get_buffer(dst, 0);
    if (rc >= 0) rc = av_frame_copy_props(dst, src);
    for (int p = 0; rc >= 0 && p < 3; ++p) {
        unsigned width = p ? (src->width + 1U) / 2 : (unsigned)src->width;
        unsigned rows = p ? (src->height + 1U) / 2 : (unsigned)src->height;
        for (unsigned y = 0; y < rows; ++y) {
            const uint8_t *in = src->data[p] + (ptrdiff_t)y * src->linesize[p];
            uint8_t *out = dst->data[p] + (ptrdiff_t)y * dst->linesize[p];
            uint64_t written;
            if (!vive_hflip_row(in, width, out, width, width, 1, &written)) {
                rc = AVERROR(EINVAL);
                break;
            }
        }
    }
    if (rc >= 0) {
        av_frame_unref(src);
        av_frame_move_ref(src, dst);
    }
    av_frame_free(&dst);
    return rc;
}
#endif

bool vr_prepare(uint64_t encoder, uint64_t frame, uint64_t display_index)
{
    const AVCodecContext *e = (const AVCodecContext *)(uintptr_t)encoder;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    if (av_frame_get_side_data(f, AV_FRAME_DATA_DISPLAYMATRIX) ||
        f->crop_top || f->crop_bottom || f->crop_left || f->crop_right)
        return ve_recode_error("frame display matrix or cropping", AVERROR_INVALIDDATA);
    if (f->format != e->pix_fmt || f->width != e->width || f->height != e->height ||
        av_cmp_q(f->sample_aspect_ratio, e->sample_aspect_ratio) ||
        f->colorspace != e->colorspace || f->color_primaries != e->color_primaries ||
        f->color_trc != e->color_trc || f->chroma_location != e->chroma_sample_location ||
        f->decode_error_flags || (f->flags & (AV_FRAME_FLAG_CORRUPT | AV_FRAME_FLAG_INTERLACED)) ||
        f->color_range != AVCOL_RANGE_MPEG || f->best_effort_timestamp == AV_NOPTS_VALUE ||
        f->time_base.num <= 0 || f->time_base.den <= 0 || display_index > INT64_MAX)
        return ve_recode_error("decoded picture outside the fixed zero-origin CFR profile", AVERROR_INVALIDDATA);
    int64_t pts = av_rescale_q(f->best_effort_timestamp, f->time_base, e->time_base);
    if (pts != (int64_t)display_index ||
        f->best_effort_timestamp != av_rescale_q(pts, e->time_base, f->time_base))
        return ve_recode_error("decoded picture outside the fixed zero-origin CFR clock", AVERROR_INVALIDDATA);
#ifdef VIVE_PARALLEL_RECODE
    if (vp_hflip_enabled()) {
        int rc = vr_hflip_picture(f);
        if (rc < 0) return ve_recode_error("horizontal flip", rc);
        trace_frame("hflip", f, 0);
    }
#endif
    f->pts = pts;
    f->time_base = e->time_base;
    f->duration = 1;
    f->pict_type = AV_PICTURE_TYPE_NONE;
    f->flags &= ~AV_FRAME_FLAG_KEY;
    return true;
}

/* Instrument the frame actually passed to avcodec_send_frame, including retry. */
bool vr_send(uint64_t encoder, uint64_t frame, uint64_t *why)
{
    bool ok = ve_send(encoder, frame, why);
    trace_frame("send", (AVFrame *)(uintptr_t)frame, ok ? 0 : -(int)*why - 1);
    return ok;
}
