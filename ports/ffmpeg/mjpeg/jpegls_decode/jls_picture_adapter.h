/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg owns frame storage, restart-marker scanning, diagnostics and the JPEG-LS context. */
#include "jpegls_decode.h"
#include "jpegls_sample_vive.h"

typedef struct {
    MJpegDecodeContext *s;
    uint8_t *zero;
} ViveJlsPicture;

static uint8_t *jls_output_row(ViveJlsPicture *picture, uint64_t y)
{
    AVFrame *frame = picture->s->picture_ptr;
    return frame->data[0] + (ptrdiff_t)y * frame->linesize[0];
}

static const uint8_t *jls_reference_row(ViveJlsPicture *picture, uint64_t previous)
{
    return previous ? jls_output_row(picture, previous - 1) : picture->zero;
}

bool ff_vive_jls_parameters(uint64_t job, uint64_t depth, uint64_t *maximum,
                            uint64_t *t1, uint64_t *t2, uint64_t *t3, uint64_t *reset)
{
    MJpegDecodeContext *s = ((ViveJlsPicture *)(uintptr_t)job)->s;
    JLSState *state = s->jls_state;
    state->near = s->Ss;
    state->bpp = depth;
    state->maxval = s->maxval;
    state->T1 = s->t1;
    state->T2 = s->t2;
    state->T3 = s->t3;
    state->reset = s->reset;
    ff_jpegls_reset_coding_parameters(state, 0);
    *maximum = state->maxval;
    *t1 = state->T1;
    *t2 = state->T2;
    *t3 = state->T3;
    *reset = state->reset;
    return true;
}

bool ff_vive_jls_start_scan(uint64_t job)
{
    MJpegDecodeContext *s = ((ViveJlsPicture *)(uintptr_t)job)->s;
    JLSState *state = s->jls_state;
    if (s->avctx->debug & FF_DEBUG_PICT_INFO) {
        av_log(s->avctx, AV_LOG_DEBUG, "JPEG-LS params: %ix%i NEAR=%i MV=%i T(%i,%i,%i) "
               "RESET=%i, LIMIT=%i, qbpp=%i, RANGE=%i\n", s->width, s->height, state->near,
               state->maxval, state->T1, state->T2, state->T3, state->reset,
               state->limit, state->qbpp, state->range);
        av_log(s->avctx, AV_LOG_DEBUG, "JPEG params: ILV=%i Pt=%i BPP=%i, scan = %i\n",
               s->Se, s->Al, s->bits, s->cur_scan);
    }
    s->restart_count = -1;
    return true;
}

bool ff_vive_jls_clear_row(uint64_t job)
{
    AVFrame *frame = ((ViveJlsPicture *)(uintptr_t)job)->s->picture_ptr;
    memset(frame->data[0], 0, frame->linesize[0]);
    return true;
}

bool ff_vive_jls_restart(uint64_t job, uint64_t *status, uint64_t *changed)
{
    MJpegDecodeContext *s = ((ViveJlsPicture *)(uintptr_t)job)->s;
    int flag = 0;
    *status = (int64_t)ff_mjpeg_handle_restart(s, &flag);
    *changed = flag;
    return true;
}

bool ff_vive_jls_reset_context(uint64_t job)
{
    ff_jpegls_init_state(((ViveJlsPicture *)(uintptr_t)job)->s->jls_state);
    return true;
}

bool ff_vive_jls_sample_size(uint64_t job, uint64_t *size)
{
    MJpegDecodeContext *s = ((ViveJlsPicture *)(uintptr_t)job)->s;
    return vive_jls_sample_layout(s->nb_components, s->bits, s->width,
                                  s->picture_ptr->linesize[0], size);
}

bool ff_vive_jls_decode_samples(uint64_t job, uint64_t y, uint64_t previous, uint64_t size,
                                uint64_t edge, uint64_t index, uint64_t *next_edge, uint64_t *next_index)
{
    ViveJlsPicture *picture = (void *)(uintptr_t)job;
    MJpegDecodeContext *s = picture->s;
    JLSState *state = s->jls_state;
    const uint8_t *last = jls_reference_row(picture, previous);
    if (!vive_jls_sample_line(last, size, jls_output_row(picture, y), size,
                              (uintptr_t)s, edge, state->near, state->T1, state->T2, state->T3,
                              state->maxval, (uint64_t)state->range * state->twonear, index, next_index))
        return false;
    *next_edge = AV_RL24(last);
    return true;
}

bool ff_vive_jls_component(uint64_t job, uint64_t y, uint64_t previous, uint64_t width,
                           uint64_t step, uint64_t component, uint64_t bits, uint64_t edge,
                           uint64_t *status, uint64_t *next_edge)
{
    ViveJlsPicture *picture = (void *)(uintptr_t)job;
    MJpegDecodeContext *s = picture->s;
    const uint8_t *last = jls_reference_row(picture, previous);
    uint8_t *current = jls_output_row(picture, y) + component;
    if (previous || s->Se == 1)
        last += component;
    *status = (int64_t)ls_decode_line(s->jls_state, s, (void *)last, current,
                                      edge, width, step, component, bits);
    *next_edge = bits == 8 ? last[0] : AV_RN16(last);
    return true;
}

bool ff_vive_jls_report(uint64_t job, uint64_t kind, uint64_t *status)
{
    MJpegDecodeContext *s = ((ViveJlsPicture *)(uintptr_t)job)->s;
    const char *const features[] = {
        "Sample interleaved image layout", "Unknown interleaved images", "16bit xfrm",
    };
    avpriv_report_missing_feature(s->avctx, "%s", features[kind]);
    *status = (int64_t)AVERROR_PATCHWELCOME;
    return true;
}

bool ff_vive_jls_color(uint64_t job, uint64_t y, uint64_t width, uint64_t off, uint64_t mode)
{
    ViveJlsPicture *picture = (void *)(uintptr_t)job;
    return vive_jls_color_row(jls_output_row(picture, y), picture->s->picture_ptr->linesize[0],
                              width, mode, off);
}

bool ff_vive_jls_normalize(uint64_t job, uint64_t y, uint64_t width, uint64_t off, uint64_t step,
                           uint64_t bits, uint64_t shift)
{
    ViveJlsPicture *picture = (void *)(uintptr_t)job;
    return vive_jls_normalize_row(jls_output_row(picture, y), picture->s->picture_ptr->linesize[0],
                                  width, bits, off, step, shift, HAVE_BIGENDIAN);
}

int ff_jpegls_decode_picture(MJpegDecodeContext *s)
{
    if (!s->jls_state) {
        s->jls_state = av_malloc(sizeof(*s->jls_state));
        if (!s->jls_state)
            return AVERROR(ENOMEM);
    }
    ViveJlsPicture picture = { s, av_mallocz(s->picture_ptr->linesize[0]) };
    if (!picture.zero)
        return AVERROR(ENOMEM);
    uint64_t status;
    bool ok = vive_jls_picture((uintptr_t)&picture, s->width, s->height, s->nb_components, s->bits,
                               s->Se, s->cur_scan, s->Al, s->xfrm, &status);
    av_free(picture.zero);
    return ok ? (int)status : AVERROR_INVALIDDATA;
}
