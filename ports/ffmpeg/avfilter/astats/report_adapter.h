/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "report.h"
#include "libavutil/intfloat.h"

bool vasts_heading(uint64_t job, uint64_t channel)
{
    if (channel)
        av_log(astats_call(job)->ctx, AV_LOG_INFO, "Channel: %u\n", (unsigned)channel);
    else
        av_log(astats_call(job)->ctx, AV_LOG_INFO, "Overall\n");
    return true;
}

bool vasts_meta(uint64_t job, uint64_t channel, uint64_t overall, const uint8_t *key,
                size_t length, uint64_t value)
{
    char name[128], text[128];
    if (channel)
        snprintf(name, sizeof(name), "lavfi.astats.%u.%.*s", (unsigned)channel, (int)length, key);
    else
        snprintf(name, sizeof(name), "lavfi.astats.%s%.*s", overall ? "Overall." : "", (int)length, key);
    snprintf(text, sizeof(text), "%f", av_int2double(value));
    av_dict_set(&astats_call(job)->frame->metadata, name, text, 0);
    return true;
}

bool vasts_number(uint64_t job, const uint8_t *label, size_t length, uint64_t value)
{
    av_log(astats_call(job)->ctx, AV_LOG_INFO, "%.*s: %f\n", (int)length, label, av_int2double(value));
    return true;
}

bool vasts_integer(uint64_t job, const uint8_t *label, size_t length, uint64_t value)
{
    av_log(astats_call(job)->ctx, AV_LOG_INFO, "%.*s: %"PRId64"\n", (int)length, label, (int64_t)value);
    return true;
}

bool vasts_depth(uint64_t job, uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    av_log(astats_call(job)->ctx, AV_LOG_INFO, "Bit depth: %u/%u/%u/%u\n",
           (unsigned)a, (unsigned)b, (unsigned)c, (unsigned)d);
    return true;
}
