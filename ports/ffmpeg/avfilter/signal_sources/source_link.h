/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SIGNAL_SOURCE_LINK_H
#define VIVE_SIGNAL_SOURCE_LINK_H
#include "signal_sources.h"
#include "libavutil/intfloat.h"

typedef bool (*ViveGenerateAudio)(AVFilterContext *, AVFrame *);
enum ViveSignalKind { VSS_SILENCE, VSS_SINE, VSS_NOISE };

typedef struct ViveSourceLink {
    AVFilterLink *out;
    int64_t *pts;
    ViveGenerateAudio generate;
} ViveSourceLink;

int ff_vive_source_clock(int64_t *duration, int rate, enum ViveSignalKind kind);
int ff_vive_source_formats(const AVFilterContext *, AVFilterFormatsConfig **, AVFilterFormatsConfig **,
                           int, const AVChannelLayout *, enum ViveSignalKind);

#define VSS_QUERY(type, kind, layout)                                                     \
static av_cold int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in,  \
                                 AVFilterFormatsConfig **out)                            \
{                                                                                         \
    const type *s = ctx->priv;                                                            \
    return ff_vive_source_formats(ctx, in, out, s->sample_rate, layout, kind);            \
}

static inline int vss_activate(AVFilterContext *ctx, int64_t *pts, int64_t duration,
                               int requested, enum ViveSignalKind kind, ViveGenerateAudio generate)
{
    ViveSourceLink link = { ctx->outputs[0], pts, generate };
    uint64_t status;
    if (!vive_source_activate((uintptr_t)&link, *pts, duration, requested,
                              ff_outlink_frame_wanted(link.out), kind, FFERROR_NOT_READY,
                              AVERROR(ENOMEM), AVERROR_BUG, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
#endif
