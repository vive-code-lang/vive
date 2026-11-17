/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "amplitude_adapter.h"
#include "crusher_adapter.h"

static bool crusher_plane(AVFilterLink *link, const AVFrame *in, AVFrame *out, unsigned plane)
{
    return va_crusher_audio(link->dst, in, out);
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    return ff_vive_amplitude_frame(link, in, link, 1, crusher_plane);
}
