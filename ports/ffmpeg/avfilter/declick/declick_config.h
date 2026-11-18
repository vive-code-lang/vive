/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "declick.h"
#include "libavutil/intreadwrite.h"

#define DC_R(p,n) (const uint8_t *)(p), (size_t)(n) * sizeof(*(p))
#define DC_W(p,n) (uint8_t *)(p), (size_t)(n) * sizeof(*(p))
#define DC_PLANE(f,ch,n) (f)->extended_data[ch], (size_t)(n) * sizeof(double)

static inline AVFilterContext *dc_ctx(uint64_t p) { return (AVFilterContext *)(uintptr_t)p; }
static inline AVFrame *dc_frame(uint64_t p) { return (AVFrame *)(uintptr_t)p; }
static inline uint64_t dc_bits(double d) { uint64_t u; memcpy(&u, &d, sizeof(u)); return u; }

typedef struct DcTransform {
    AVTXContext *fwd, *inv;
    av_tx_fn forward, inverse;
    double *x, *y, *a, *b;
} DcTransform;

bool vdeclick_fft(uint64_t job, uint64_t pass)
{
    DcTransform *t = (DcTransform *)(uintptr_t)job;
    if (pass == 2)
        t->inverse(t->inv, t->a, t->x, sizeof(AVComplexDouble));
    else
        t->forward(t->fwd, pass ? t->b : t->a, pass ? t->y : t->x, sizeof(double));
    return true;
}

static int dc_make_window(AudioDeclickContext *s, size_t tx_size, uint64_t inverse_scale)
{
    DcTransform t = { 0 };
    size_t extent = tx_size + 2;
    double scale = 1.;
    int err = av_tx_init(&t.fwd, &t.forward, AV_TX_DOUBLE_RDFT, 0, tx_size, &scale, 0);
    if (err < 0)
        goto end;
    memcpy(&scale, &inverse_scale, sizeof(scale));
    err = av_tx_init(&t.inv, &t.inverse, AV_TX_DOUBLE_RDFT, 1, tx_size, &scale, 0);
    if (err < 0)
        goto end;
    t.x = av_calloc(extent, sizeof(double));
    t.y = av_calloc(extent, sizeof(double));
    t.a = av_calloc(extent, sizeof(double));
    t.b = av_calloc(extent, sizeof(double));
    if (!t.x || !t.y || !t.a || !t.b)
        err = AVERROR(ENOMEM);
    else if (!vive_dc_window((uintptr_t)&t, DC_W(t.x,extent), DC_W(t.y,extent),
                              DC_W(t.a,extent), DC_W(t.b,extent), DC_W(s->window_func_lut,s->window_size),
                              s->window_size, s->hop_size, tx_size, HAVE_BIGENDIAN))
        err = AVERROR_BUG;
end:
    av_tx_uninit(&t.fwd);
    av_tx_uninit(&t.inv);
    av_free(t.x); av_free(t.y); av_free(t.a); av_free(t.b);
    return err;
}

static void dc_dispose(AudioDeclickContext *s)
{
    av_audio_fifo_free(s->fifo);  s->fifo = NULL;
    av_audio_fifo_free(s->efifo); s->efifo = NULL;
    av_freep(&s->window_func_lut);
    av_frame_free(&s->enabled);
    av_frame_free(&s->in);
    av_frame_free(&s->out);
    av_frame_free(&s->buffer);
    av_frame_free(&s->is);
    if (s->chan) {
        for (int ch = 0; ch < s->nb_channels; ch++) {
            DeclickChannel *c = &s->chan[ch];
            av_freep(&c->acoefficients); av_freep(&c->acorrelation); av_freep(&c->tmp);
            av_freep(&c->auxiliary); av_freep(&c->interpolated); av_freep(&c->index);
            av_freep(&c->click); av_freep(&c->histogram);
            av_freep(&c->matrix); av_freep(&c->vector); av_freep(&c->y);
        }
        av_freep(&s->chan);
    }
}

static int init(AVFilterContext *ctx)
{
    AudioDeclickContext *s = ctx->priv;
    s->is_declip = !strcmp(ctx->filter->name, "adeclip");
    return 0;
}

static int config_input(AVFilterLink *inlink)
{
    AudioDeclickContext *s = inlink->dst->priv;
    uint64_t w, order, burst, hop, skip, tx, inverse;
    int err;
    dc_dispose(s);
    if (!vive_dc_geometry(s->progress, sizeof(s->progress), inlink->sample_rate, dc_bits(s->w),
                          dc_bits(s->overlap), dc_bits(s->ar), dc_bits(s->burst), s->method,
                          &w, &order, &burst, &hop, &skip, &tx, &inverse))
        return AVERROR_BUG;
    s->window_size = w; s->ar_order = order; s->nb_burst_samples = burst;
    s->hop_size = hop; s->overlap_skip = skip; s->nb_channels = inlink->ch_layout.nb_channels;
    s->window_func_lut = av_calloc(w, sizeof(*s->window_func_lut));
    if (!s->window_func_lut)
        return AVERROR(ENOMEM);
    if ((err = dc_make_window(s, tx, inverse)) < 0)
        return err;

    s->enabled = ff_get_audio_buffer(inlink, w);
    s->in = ff_get_audio_buffer(inlink, w);
    s->out = ff_get_audio_buffer(inlink, w);
    s->buffer = ff_get_audio_buffer(inlink, 2 * w);
    s->is = ff_get_audio_buffer(inlink, w);
    if (!s->enabled || !s->in || !s->out || !s->buffer || !s->is)
        return AVERROR(ENOMEM);
    s->efifo = av_audio_fifo_alloc(inlink->format, 1, w);
    s->fifo = av_audio_fifo_alloc(inlink->format, s->nb_channels, w);
    if (!s->efifo || !s->fifo)
        return AVERROR(ENOMEM);
    if (skip)
        av_audio_fifo_write(s->fifo, (void **)s->in->extended_data, skip);
    s->chan = av_calloc(s->nb_channels, sizeof(*s->chan));
    if (!s->chan)
        return AVERROR(ENOMEM);
    for (int ch = 0; ch < s->nb_channels; ch++) {
        DeclickChannel *c = &s->chan[ch];
        c->acoefficients = av_calloc(order + 1, sizeof(double));
        c->acorrelation = av_calloc(order + 1, sizeof(double));
        c->tmp = av_calloc(order, sizeof(double));
        c->auxiliary = av_calloc(order + 1, sizeof(double));
        c->interpolated = av_calloc(w, sizeof(double));
        c->index = av_calloc(w, sizeof(*c->index));
        c->click = av_calloc(w, sizeof(*c->click));
        if (!c->acoefficients || !c->acorrelation || !c->tmp || !c->auxiliary ||
            !c->interpolated || !c->index || !c->click)
            return AVERROR(ENOMEM);
    }
    return 0;
}

bool vdeclick_summary(uint64_t ctx, uint64_t clips, uint64_t errors, uint64_t samples, uint64_t percent)
{
    double value;
    memcpy(&value, &percent, sizeof(value));
    av_log(dc_ctx(ctx), AV_LOG_INFO, "Detected %s in %"PRId64" of %"PRId64" samples (%g%%).\n",
           clips ? "clips" : "clicks", (int64_t)errors, (int64_t)samples, value);
    return true;
}

static void uninit(AVFilterContext *ctx)
{
    AudioDeclickContext *s = ctx->priv;
    vive_dc_summary((uintptr_t)ctx, s->progress, sizeof(s->progress), s->is_declip);
    dc_dispose(s);
}
