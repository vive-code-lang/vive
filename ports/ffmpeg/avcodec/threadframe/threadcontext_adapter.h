/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define THREAD_FIELD(name) { offsetof(AVCodecContext, name), sizeof(((AVCodecContext *)0)->name) }
static const uint32_t wk_codec_fields[][2] = {
    THREAD_FIELD(time_base), THREAD_FIELD(framerate), THREAD_FIELD(width), THREAD_FIELD(height),
    THREAD_FIELD(pix_fmt), THREAD_FIELD(sw_pix_fmt), THREAD_FIELD(coded_width), THREAD_FIELD(coded_height),
    THREAD_FIELD(has_b_frames), THREAD_FIELD(idct_algo),
#if FF_API_CODEC_PROPS
FF_DISABLE_DEPRECATION_WARNINGS
    THREAD_FIELD(properties),
FF_ENABLE_DEPRECATION_WARNINGS
#endif
    THREAD_FIELD(bits_per_coded_sample), THREAD_FIELD(sample_aspect_ratio), THREAD_FIELD(profile),
    THREAD_FIELD(level), THREAD_FIELD(bits_per_raw_sample), THREAD_FIELD(color_primaries), THREAD_FIELD(alpha_mode),
    THREAD_FIELD(color_trc), THREAD_FIELD(colorspace), THREAD_FIELD(color_range), THREAD_FIELD(chroma_sample_location),
    THREAD_FIELD(sample_rate), THREAD_FIELD(sample_fmt)
};
static const uint32_t wk_user_fields[][2] = {
    THREAD_FIELD(flags), THREAD_FIELD(draw_horiz_band), THREAD_FIELD(get_buffer2), THREAD_FIELD(opaque),
    THREAD_FIELD(debug), THREAD_FIELD(slice_flags), THREAD_FIELD(flags2), THREAD_FIELD(export_side_data),
    THREAD_FIELD(skip_loop_filter), THREAD_FIELD(skip_idct), THREAD_FIELD(skip_frame), THREAD_FIELD(frame_num)
};
#undef THREAD_FIELD

bool ff_wctx_fields(uint64_t dst, uint64_t src, uint64_t user)
{
    const uint32_t (*fields)[2] = user ? wk_user_fields : wk_codec_fields;
    return vive_thread_context_copy((const uint8_t *)tf_ctx(src), sizeof(AVCodecContext),
                                    (uint8_t *)tf_ctx(dst), sizeof(AVCodecContext),
                                    (const uint8_t *)fields, user ? sizeof(wk_user_fields) : sizeof(wk_codec_fields),
                                    HAVE_BIGENDIAN);
}
bool ff_wctx_hooks(uint64_t dst, uint64_t *codec, uint64_t *normal, uint64_t *user)
{
    const FFCodec *c = ffcodec(tf_ctx(dst)->codec);
    *codec = (uintptr_t)c;
    *normal = !!c->update_thread_context;
    *user = !!c->update_thread_context_for_user;
    return true;
}
bool ff_wctx_call_hook(uint64_t codec, uint64_t dst, uint64_t src, uint64_t user, uint64_t *rc)
{
    const FFCodec *c = (const FFCodec *)(uintptr_t)codec;
    *rc = (uint32_t)(user ? c->update_thread_context_for_user(tf_ctx(dst),tf_ctx(src))
                         : c->update_thread_context(tf_ctx(dst),tf_ctx(src)));
    return true;
}
bool ff_wctx_channels(uint64_t dst, uint64_t src, uint64_t *rc)
{
    *rc = (uint32_t)av_channel_layout_copy(&tf_ctx(dst)->ch_layout, &tf_ctx(src)->ch_layout);
    return true;
}
bool ff_wctx_frames(uint64_t dst, uint64_t src, uint64_t *dr, uint64_t *sr, uint64_t *dd, uint64_t *sd)
{
    const AVBufferRef *d = tf_ctx(dst)->hw_frames_ctx, *s = tf_ctx(src)->hw_frames_ctx;
    *dr = (uintptr_t)d;
    *sr = (uintptr_t)s;
    *dd = d ? (uintptr_t)d->data : 0;
    *sd = s ? (uintptr_t)s->data : 0;
    return true;
}
bool ff_wctx_drop_frames(uint64_t dst) { av_buffer_unref(&tf_ctx(dst)->hw_frames_ctx); return true; }
bool ff_wctx_retain_frames(uint64_t dst, uint64_t src, uint64_t *got)
{
    tf_ctx(dst)->hw_frames_ctx = av_buffer_ref(tf_ctx(src)->hw_frames_ctx);
    *got = !!tf_ctx(dst)->hw_frames_ctx;
    return true;
}
bool ff_wctx_flags(uint64_t dst, uint64_t src) { tf_ctx(dst)->hwaccel_flags = tf_ctx(src)->hwaccel_flags; return true; }
bool ff_wctx_pool(uint64_t dst, uint64_t src)
{
    av_refstruct_replace(&tf_ctx(dst)->internal->pool, tf_ctx(src)->internal->pool);
    return true;
}
bool ff_wctx_sync_decode(uint64_t dst, uint64_t src) { ff_decode_internal_sync(tf_ctx(dst), tf_ctx(src)); return true; }
bool ff_wctx_check(uint64_t dst, uint64_t thread)
{
    av_assert0(tf_thread(thread)->hwaccel_threadsafe || (!tf_ctx(dst)->hwaccel && !tf_ctx(dst)->internal->hwaccel_priv_data));
    return true;
}
bool ff_wctx_safe(uint64_t t, uint64_t *safe) { *safe = tf_thread(t)->hwaccel_threadsafe; return true; }
bool ff_wctx_same(uint64_t dst, uint64_t src, uint64_t *same) { *same = tf_ctx(dst)->hwaccel == tf_ctx(src)->hwaccel; return true; }
bool ff_wctx_uninit(uint64_t dst) { ff_hwaccel_uninit(tf_ctx(dst)); return true; }
bool ff_wctx_source(uint64_t src, uint64_t *h, uint64_t *size, uint64_t *hook)
{
    const FFHWAccel *hw = ffhwaccel(tf_ctx(src)->hwaccel);
    *h = (uintptr_t)hw;
    *size = hw->priv_data_size;
    *hook = !!hw->update_thread_context;
    return true;
}
bool ff_wctx_has(uint64_t dst, uint64_t *present) { *present = !!tf_ctx(dst)->hwaccel; return true; }
bool ff_wctx_alloc(uint64_t dst, uint64_t hw, uint64_t size, uint64_t *got)
{
    av_assert0(((const FFHWAccel *)(uintptr_t)hw)->update_thread_context);
    tf_ctx(dst)->internal->hwaccel_priv_data = av_mallocz(size);
    *got = !!tf_ctx(dst)->internal->hwaccel_priv_data;
    return true;
}
bool ff_wctx_bind(uint64_t dst, uint64_t src) { tf_ctx(dst)->hwaccel = tf_ctx(src)->hwaccel; return true; }
bool ff_wctx_check_same(uint64_t dst, uint64_t src) { av_assert0(tf_ctx(dst)->hwaccel == tf_ctx(src)->hwaccel); return true; }
bool ff_wctx_update(uint64_t handle, uint64_t dst, uint64_t src, uint64_t *rc)
{
    const FFHWAccel *hw = (const FFHWAccel *)(uintptr_t)handle;
    *rc = (uint32_t)hw->update_thread_context(tf_ctx(dst), tf_ctx(src));
    return true;
}
bool ff_wctx_log(uint64_t dst) { av_log(tf_ctx(dst), AV_LOG_ERROR, "Error propagating hwaccel state\n"); return true; }
bool ff_wctx_memory(uint64_t *rc) { *rc = (uint32_t)AVERROR(ENOMEM); return true; }
bool ff_wctx_props(uint64_t ctx, uint64_t *packet) { *packet = (uintptr_t)tf_ctx(ctx)->internal->last_pkt_props; return true; }
bool ff_wctx_copy_props(uint64_t dst, uint64_t src, uint64_t *rc)
{
    *rc = (uint32_t)av_packet_copy_props(wk_packet(dst), wk_packet(src));
    return true;
}
