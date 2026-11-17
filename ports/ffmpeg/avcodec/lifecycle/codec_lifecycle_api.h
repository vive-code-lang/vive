/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codec_lifecycle.h>
#define CL_PTR(T, p) ((T *)(uintptr_t)(p))
#define CL_WORD(p) ((uint64_t)(uintptr_t)(p))
#define CL_INT(i) ((uint64_t)(int64_t)(i))
#define CL_CALL(name, ...) av_assert0(vive_clife_##name(__VA_ARGS__))

#define CL_READ(name, T, field) \
    bool ff_vive_cl_##name(uint64_t raw, uint64_t *out) \
    { T *s = CL_PTR(T, raw); *out = (field); return true; }
#define CL_STEP(name, T, expression) \
    bool ff_vive_cl_##name(uint64_t raw) \
    { T *s = CL_PTR(T, raw); expression; return true; }

CL_READ(state, AVCodecContext, CL_WORD(s->internal))
CL_READ(codec, AVCodecContext, CL_WORD(s->codec))
CL_READ(decoder, const AVCodec, ff_codec_is_decoder(s))
CL_READ(encoder_pool, AVCodecInternal, CL_WORD(s->frame_thread_encoder))
CL_READ(has_flush, const AVCodec, !!ffcodec(s)->flush)
CL_READ(encoder_can_flush, const AVCodec, !!(s->capabilities & AV_CODEC_CAP_ENCODER_FLUSH))
CL_READ(threads_count, AVCodecContext, CL_INT(s->thread_count))
CL_READ(thread_context, AVCodecInternal, CL_WORD(s->thread_ctx))
CL_READ(needs_close, AVCodecInternal, s->needs_close)
CL_READ(has_close, const AVCodec, !!ffcodec(s)->close)
CL_READ(frame, AVCodecInternal, CL_WORD(s->buffer_frame))
CL_READ(packet, AVCodecInternal, CL_WORD(s->buffer_pkt))
CL_READ(private_class, const AVCodec, CL_WORD(s->priv_class))
CL_READ(private_data, AVCodecContext, CL_WORD(s->priv_data))
CL_READ(rect_count, AVSubtitle, s->num_rects)

bool ff_vive_cl_threads(uint64_t *out) { *out = HAVE_THREADS; return true; }
bool ff_vive_cl_invalid(uint64_t *out) { *out = CL_INT(AVERROR(EINVAL)); return true; }
CL_READ(frame_thread, AVCodecContext, !!(s->active_thread_type & FF_THREAD_FRAME))
CL_READ(frame_worker, AVCodecInternal, s->is_frame_mt)
bool ff_vive_cl_flush_callback(uint64_t ctx, uint64_t codec)
{ ffcodec(CL_PTR(const AVCodec,codec))->flush(CL_PTR(AVCodecContext,ctx)); return true; }
bool ff_vive_cl_close_callback(uint64_t ctx, uint64_t codec)
{ ffcodec(CL_PTR(const AVCodec,codec))->close(CL_PTR(AVCodecContext,ctx)); return true; }
bool ff_vive_cl_receive_decoder(uint64_t ctx, uint64_t frame, uint64_t flags, uint64_t *rc)
{ *rc = CL_INT(ff_decode_receive_frame(CL_PTR(AVCodecContext,ctx), CL_PTR(AVFrame,frame), (unsigned)flags)); return true; }
bool ff_vive_cl_receive_encoder(uint64_t ctx, uint64_t frame, uint64_t *rc)
{ *rc = CL_INT(ff_encode_receive_frame(CL_PTR(AVCodecContext,ctx), CL_PTR(AVFrame,frame))); return true; }
bool ff_vive_cl_rect_at(uint64_t sub, uint64_t index, uint64_t *rect)
{ *rect = CL_WORD(CL_PTR(AVSubtitle,sub)->rects[index]); return true; }
bool ff_vive_cl_release_rect(uint64_t sub, uint64_t index)
{ av_freep(&CL_PTR(AVSubtitle,sub)->rects[index]); return true; }
bool ff_vive_cl_release_plane(uint64_t rect, uint64_t i)
{ av_freep(&CL_PTR(AVSubtitleRect,rect)->data[i]); return true; }

CL_STEP(warn_flush, AVCodecContext, av_log(s,AV_LOG_WARNING,"Ignoring attempt to flush encoder that doesn't support it\n"))
CL_STEP(flush_encoder, AVCodecContext, ff_encode_flush_buffers(s))
CL_STEP(flush_decoder, AVCodecContext, ff_decode_flush_buffers(s))
CL_STEP(clear_drain, AVCodecInternal, s->draining = s->draining_done = 0)
CL_STEP(unref_frame, AVFrame, av_frame_unref(s))
CL_STEP(unref_packet, AVPacket, av_packet_unref(s))
CL_STEP(flush_threads, AVCodecContext, if (HAVE_THREADS) ff_thread_flush(s))
CL_STEP(stop_threads, AVCodecContext, if (HAVE_THREADS) ff_thread_free(s))
CL_STEP(release_bytes, AVCodecInternal, s->byte_buffer_size = 0; av_freep(&s->byte_buffer))
CL_STEP(release_buffer_frame, AVCodecInternal, av_frame_free(&s->buffer_frame))
CL_STEP(release_buffer_packet, AVCodecInternal, av_packet_free(&s->buffer_pkt))
CL_STEP(release_packet_props, AVCodecInternal, av_packet_free(&s->last_pkt_props))
CL_STEP(release_input_packet, AVCodecInternal, av_packet_free(&s->in_pkt))
CL_STEP(release_input_frame, AVCodecInternal, av_frame_free(&s->in_frame))
CL_STEP(release_recon_frame, AVCodecInternal, av_frame_free(&s->recon_frame))
CL_STEP(release_pool, AVCodecInternal, av_refstruct_unref(&s->pool))
CL_STEP(release_progress, AVCodecInternal, av_refstruct_pool_uninit(&s->progress_frame_pool))
CL_STEP(uninit_decoder, AVCodecContext, ff_decode_internal_uninit(s))
CL_STEP(uninit_accel, AVCodecContext, ff_hwaccel_uninit(s))
CL_STEP(release_bsf, AVCodecInternal, av_bsf_free(&s->bsf))
CL_STEP(release_internal, AVCodecContext, av_freep(&s->internal))
CL_STEP(release_coded_sides, AVCodecContext, av_packet_side_data_free(&s->coded_side_data, &s->nb_coded_side_data))
CL_STEP(release_frame_sides, AVCodecContext, av_frame_side_data_free(&s->decoded_side_data, &s->nb_decoded_side_data))
CL_STEP(release_hw_frames, AVCodecContext, av_buffer_unref(&s->hw_frames_ctx))
CL_STEP(release_device, AVCodecContext, av_buffer_unref(&s->hw_device_ctx))
CL_STEP(release_options, void, av_opt_free(s))
CL_STEP(release_private, AVCodecContext, av_freep(&s->priv_data))
CL_STEP(release_extra, AVCodecContext, av_freep(&s->extradata); s->extradata_size = 0)
CL_STEP(release_subtitle_header, AVCodecContext, av_freep(&s->subtitle_header))
CL_STEP(clear_identity, AVCodecContext, s->codec = NULL; s->active_thread_type = 0)
CL_STEP(release_text, AVSubtitleRect, av_freep(&s->text))
CL_STEP(release_ass, AVSubtitleRect, av_freep(&s->ass))
CL_STEP(release_rects, AVSubtitle, av_freep(&s->rects))
CL_STEP(clear_subtitle, AVSubtitle, memset(s, 0, sizeof(*s)))

bool ff_vive_cl_close_encoder_pool(uint64_t ctx)
{
#if CONFIG_FRAME_THREAD_ENCODER
    ff_frame_thread_encoder_free(CL_PTR(AVCodecContext,ctx));
#endif
    return true;
}
bool ff_vive_cl_release_icc(uint64_t state)
{
#if CONFIG_LCMS2
    ff_icc_context_uninit(&CL_PTR(AVCodecInternal,state)->icc);
#endif
    return true;
}

int avcodec_is_open(AVCodecContext *ctx)
{ uint64_t yes; CL_CALL(is_open, CL_WORD(ctx), &yes); return (int)yes; }
void avcodec_flush_buffers(AVCodecContext *ctx) { CL_CALL(flush, CL_WORD(ctx)); }
void avsubtitle_free(AVSubtitle *sub) { CL_CALL(free_subtitle, CL_WORD(sub)); }
av_cold void ff_codec_close(AVCodecContext *ctx) { CL_CALL(close, CL_WORD(ctx)); }

int attribute_align_arg avcodec_receive_frame_flags(AVCodecContext *ctx, AVFrame *frame, unsigned flags)
{ uint64_t rc; CL_CALL(receive, CL_WORD(ctx), CL_WORD(frame), flags, &rc); return (int)rc; }
int avcodec_receive_frame(AVCodecContext *ctx, AVFrame *frame)
{ return avcodec_receive_frame_flags(ctx, frame, 0); }
