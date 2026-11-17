/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_containers.h>
typedef struct { AVFormatContext *s; AVStream *stream; } AACInput;
#define AAC_INPUT(name) ff_loasd_##name
#include <aac_container_stream.h>
#undef AAC_INPUT

static int loas_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_loas_probe(p->buf, p->buf_size, AVPROBE_SCORE_EXTENSION, &score) ? (int)score : 0;
}

static int loas_read_header(AVFormatContext *s)
{
    AACInput job = { .s = s };
    uint64_t status;
    return vive_loasd_header((uintptr_t)&job, AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_BUG;
}
