/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_demux_timestamps.h"

bool ffdts_to_us(uint64_t job, uint64_t value, uint64_t pass, uint64_t *result)
{
    const AVPacket *p = (const AVPacket *)(uintptr_t)job;
    *result = av_rescale_q_rnd((int64_t)value, p->time_base, AV_TIME_BASE_Q,
                              AV_ROUND_NEAR_INF | (pass ? AV_ROUND_PASS_MINMAX : 0));
    return true;
}
bool ffdts_from_us(uint64_t job, uint64_t value, uint64_t *result)
{
    const AVPacket *p = (const AVPacket *)(uintptr_t)job;
    *result = av_rescale_q((int64_t)value, AV_TIME_BASE_Q, p->time_base);
    return true;
}
bool ffdts_exceeds(uint64_t delta, uint64_t limit, uint64_t *large)
{
    float threshold = limit ? dts_error_threshold : dts_delta_threshold;
    *large = (int64_t)delta > threshold * AV_TIME_BASE;
    return true;
}
