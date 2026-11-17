/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef AVFILTER_VIVE_AUDIO_DYNAMICS_H
#define AVFILTER_VIVE_AUDIO_DYNAMICS_H
#include "libavutil/audio_fifo.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/formats.h"

typedef struct DynamicsContext {
    const AVClass *class;
    union {
        double controls[10];
        struct { double level_in, level_sc, attack, release, threshold, ratio, knee, makeup, mix, range; };
    };
    int link, detection, mode, gate;
    double curve[12], slope;
    AVAudioFifo *fifo[2];
    int64_t pts;
} DynamicsContext;

int ff_vive_dynamics_config(AVFilterContext *ctx, int gate, int sample_rate);
int ff_vive_dynamics_sidechain_config(AVFilterLink *out, int gate);
int ff_vive_dynamics_frame(AVFilterLink *link, AVFrame *in);
int ff_vive_dynamics_activate(AVFilterContext *ctx);
void ff_vive_dynamics_close(AVFilterContext *ctx);
int ff_vive_dynamics_formats(const AVFilterContext *, AVFilterFormatsConfig **, AVFilterFormatsConfig **);
#endif
