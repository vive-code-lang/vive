/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "response_api.h"
#include "libavutil/intfloat.h"

static void draw_response(AVFilterContext *ctx, AVFrame *out, int sample_rate)
{
    AudioIIRContext *s = ctx->priv;
    uint64_t channel, item_bytes, label_count;
    size_t size = (size_t)out->linesize[0] * s->h;
    double values[6];
    char labels[6][32];

    if (!vive_iir_response_layout(s->ir_channel, s->channels, s->format, &channel, &item_bytes))
        return;
    IIRChannel *filter = &s->iir[channel];
    uint8_t *work = av_malloc_array(s->w, 3 * sizeof(double));
    bool drawn = vive_iir_response_plot((uint8_t *)filter->ab[1], filter->nb_ab[1] * item_bytes,
                                        (uint8_t *)filter->ab[0], filter->nb_ab[0] * item_bytes,
                                        out->data[0], size, work, work ? (size_t)s->w * 3 * sizeof(double) : 0,
                                        (uint8_t *)values, sizeof(values), s->w, s->h, out->linesize[0],
                                        sample_rate, s->format, av_double2int(filter->g), HAVE_BIGENDIAN, &label_count);
    av_free(work);
    if (!drawn || !label_count)
        return;
    for (unsigned i = 0; i < label_count; i++)
        snprintf(labels[i], sizeof(labels[i]), "%.2f", values[i]);
    vive_iir_response_labels(out->data[0], size, avpriv_cga_font_get(), 256 * 8,
                             (const uint8_t *)labels, sizeof(labels), out->linesize[0]);
}
