/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Copyright (c) 2010, Google, Inc. */
#include "vive_libvpx_setup.h"

typedef struct VpxControl {
    AVCodecContext *av;
    enum vp8e_enc_control_id id;
    int value, *pointer;
} VpxControl;

bool ff_vive_libvpx_send_control(uint64_t handle, uint64_t alpha, uint64_t *status)
{
    VpxControl *c = (VpxControl *)(uintptr_t)handle;
    VPxContext *v = c->av->priv_data;
    vpx_codec_ctx_t *encoder = alpha ? &v->encoder_alpha : &v->encoder;
    int rc = c->pointer ? vpx_codec_control(encoder, c->id, c->pointer) : vpx_codec_control(encoder, c->id, c->value);
    if (rc != VPX_CODEC_OK) {
        char msg[80];
        snprintf(msg, sizeof(msg), "Failed to set %s %scodec control", ctlidstr[c->id], alpha ? "alpha " : "");
        log_encoder_error(c->av, encoder, msg);
    }
    *status = rc == VPX_CODEC_OK ? 0 : (int64_t)AVERROR(EINVAL);
    return true;
}

static int run_vpx_control(VpxControl *control)
{
    VPxContext *v = control->av->priv_data;
    char label[80];
    uint64_t result;
    snprintf(label, sizeof(label), "%s:", ctlidstr[control->id]);
    av_log(control->av, AV_LOG_DEBUG, "  %*s%d\n", -30, label, control->pointer ? *control->pointer : control->value);
    av_assert0(vive_libvpx_control((uintptr_t)control, v->is_alpha, !!control->pointer,
                                  control->id == VP9E_SET_COLOR_SPACE, &result));
    return (int)result;
}

static av_cold int codecctl_int(AVCodecContext *av, enum vp8e_enc_control_id id, int value)
{
    VpxControl control = { .av = av, .id = id, .value = value };
    return run_vpx_control(&control);
}

#if VPX_ENCODER_ABI_VERSION >= 12
static av_cold int codecctl_intp(AVCodecContext *av, enum vp8e_enc_control_id id, int *pointer)
{
    VpxControl control = { .av = av, .id = id, .pointer = pointer };
    return run_vpx_control(&control);
}
#endif

bool ff_vive_libvpx_display_level(uint64_t handle)
{
#if VPX_ENCODER_ABI_VERSION >= 12
    AVCodecContext *av = (AVCodecContext *)(uintptr_t)handle;
    int level = 0;
    if (!codecctl_intp(av, VP9E_GET_LEVEL, &level)) av_log(av, AV_LOG_INFO, "Encoded level %.1f\n", level * 0.1);
#endif
    return true;
}

bool ff_vive_libvpx_destroy_main(uint64_t handle)
{
    VPxContext *v = ((AVCodecContext *)(uintptr_t)handle)->priv_data;
    av_freep(&v->ts_layer_flags);
    vpx_codec_destroy(&v->encoder);
    return true;
}

bool ff_vive_libvpx_destroy_alpha(uint64_t handle)
{
    VPxContext *v = ((AVCodecContext *)(uintptr_t)handle)->priv_data;
    vpx_codec_destroy(&v->encoder_alpha);
    av_freep(&v->rawimg_alpha.planes[VPX_PLANE_U]);
    av_freep(&v->rawimg_alpha.planes[VPX_PLANE_V]);
    return true;
}

bool ff_vive_libvpx_release(uint64_t handle)
{
    AVCodecContext *av = (AVCodecContext *)(uintptr_t)handle;
    VPxContext *v = av->priv_data;
    av_freep(&v->twopass_stats.buf);
    av_freep(&av->stats_out);
    free_frame_list(v->coded_frame_list);
    free_frame_list(v->alpha_coded_frame_list);
    if (v->fifo) fifo_free(&v->fifo);
    return true;
}

static av_cold int vpx_free(AVCodecContext *av)
{
    VPxContext *v = av->priv_data;
    av_assert0(vive_libvpx_encoder_close((uintptr_t)av, IS_VP9(av), v->level >= 0,
                                        !!(av->flags & AV_CODEC_FLAG_PASS1), v->is_alpha));
    return 0;
}
