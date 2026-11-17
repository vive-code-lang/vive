/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RAW_VIDEO_PROBE_ADAPTER_H
#define VIVE_RAW_VIDEO_PROBE_ADAPTER_H
#include "libavformat/avformat.h"
#include "vive_h26x_raw_probe.h"

static inline int ff_vive_raw_video_probe(const AVProbeData *probe, ViveRawVideoProbe *scan)
{
    size_t size = probe->buf_size > 0 ? probe->buf_size : 0;
    size_t bytes = probe->buf ? size + AVPROBE_PADDING_SIZE : 0;
    uint64_t score;
    return scan(probe->buf, bytes, size, AVPROBE_SCORE_EXTENSION, &score) ? (int)score : 0;
}
#endif
