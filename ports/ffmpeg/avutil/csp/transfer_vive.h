/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "vive_transfer.h"

/* Stable native callbacks preserve the identity of shared transfer curves. */
static double csp_apply_curve(unsigned kind, int inverse, double x)
{
    uint64_t value;
    av_assert0(vive_csp_curve(kind, inverse, av_double2int(x), &value));
    return av_int2double(value);
}

static void csp_apply_display(unsigned kind, int inverse, double white, double black, double rgb[3])
{
    av_assert0(vive_csp_eotf(kind, inverse, av_double2int(white), av_double2int(black),
                             (uint8_t *)rgb, 3 * sizeof(*rgb), HAVE_BIGENDIAN));
}

#define CSP_SCALAR(name, id) \
    static double csp_enc_##name(double x) { return csp_apply_curve(id, 0, x); } \
    static double csp_dec_##name(double x) { return csp_apply_curve(id, 1, x); }
#define CSP_DISPLAY(name, id) \
    static void csp_show_##name(double w, double b, double rgb[3]) { csp_apply_display(id, 0, w, b, rgb); } \
    static void csp_hide_##name(double w, double b, double rgb[3]) { csp_apply_display(id, 1, w, b, rgb); }
#define CSP_SCALAR_CURVES(X) \
    X(bt709,1) X(gamma22,4) X(gamma28,5) X(smpte240,7) X(log,9) X(log_sqrt,10) \
    X(xvycc,11) X(bt1361,12) X(srgb,13) X(pq,16) X(dci,17) X(hlg,18) X(vlog,19)
#define CSP_DISPLAY_CURVES(X) \
    X(bt1886,1) X(gamma22,4) X(gamma28,5) X(linear,8) X(srgb,13) X(pq,16) X(dci,17) X(hlg,18)
CSP_SCALAR_CURVES(CSP_SCALAR)
CSP_DISPLAY_CURVES(CSP_DISPLAY)

static double csp_identity(double x) { return csp_apply_curve(8, 0, x); }
#define CSP_TR_PAIR(name, id) [id] = { csp_enc_##name, csp_dec_##name },
#define CSP_DM_PAIR(name, id) [id] = { csp_show_##name, csp_hide_##name },
static const av_csp_trc_function csp_scalar_callbacks[][2] = {
    CSP_SCALAR_CURVES(CSP_TR_PAIR) [8] = { csp_identity, csp_identity }
};
static const av_csp_eotf_function csp_display_callbacks[][2] = { CSP_DISPLAY_CURVES(CSP_DM_PAIR) };
#undef CSP_SCALAR
#undef CSP_DISPLAY
#undef CSP_SCALAR_CURVES
#undef CSP_DISPLAY_CURVES
#undef CSP_TR_PAIR
#undef CSP_DM_PAIR

static unsigned csp_native_kind(enum AVColorTransferCharacteristic trc, int display)
{
    uint64_t kind;
    av_assert0(vive_csp_transfer_kind((unsigned)trc, display, &kind));
    return kind;
}

av_csp_trc_function av_csp_trc_func_from_id(enum AVColorTransferCharacteristic trc)
{
    return csp_scalar_callbacks[csp_native_kind(trc, 0)][0];
}
av_csp_trc_function av_csp_trc_func_inv_from_id(enum AVColorTransferCharacteristic trc)
{
    return csp_scalar_callbacks[csp_native_kind(trc, 0)][1];
}
av_csp_eotf_function av_csp_itu_eotf(enum AVColorTransferCharacteristic trc)
{
    return csp_display_callbacks[csp_native_kind(trc, 1)][0];
}
av_csp_eotf_function av_csp_itu_eotf_inv(enum AVColorTransferCharacteristic trc)
{
    return csp_display_callbacks[csp_native_kind(trc, 1)][1];
}
