/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_cbs_job.h>

bool ff_vive_cbs_enable_trace(uint64_t ref)
{
    CodedBitstreamContext *c = *vive_cbs_job(ref)->input;
    c->trace_enable = 1;
    c->trace_level = AV_LOG_INFO;
    c->trace_context = c;
    c->trace_read_callback = ff_cbs_trace_read_log;
    return true;
}

bool ff_vive_cbs_timestamps(uint64_t ref, uint64_t *flags, uint64_t *pts,
                            uint64_t *dts, uint64_t *duration)
{
    const AVPacket *p = vive_cbs_job(ref)->packet;
    *flags = p->flags;
    *pts = p->pts;
    *dts = p->dts;
    *duration = p->duration;
    return true;
}

bool ff_vive_cbs_log_packet(uint64_t ref, uint64_t fields)
{
    ViveCBSJob *j = vive_cbs_job(ref);
    const AVPacket *p = j->packet;
    char text[256] = { 0 };
    if (fields & 1)
        av_strlcat(text, ", key frame", sizeof(text));
    if (fields & 2)
        av_strlcat(text, ", corrupt", sizeof(text));
    if (fields & 4)
        av_strlcatf(text, sizeof(text), ", pts %"PRId64, p->pts);
    else
        av_strlcat(text, ", no pts", sizeof(text));
    if (fields & 8)
        av_strlcatf(text, sizeof(text), ", dts %"PRId64, p->dts);
    else
        av_strlcat(text, ", no dts", sizeof(text));
    if (fields & 16)
        av_strlcatf(text, sizeof(text), ", duration %"PRId64, p->duration);
    av_log(j->bsf, AV_LOG_INFO, "Packet: %d bytes%s.\n", p->size, text);
    return true;
}

static int trace_headers_init(AVBSFContext *bsf)
{
    TraceHeadersContext *s = bsf->priv_data;
    ViveCBSJob j = { bsf, NULL, &s->cbc, &s->cbc, &s->fragment, AVERROR(EINVAL) };
    return vive_cbs_trace_init((uintptr_t)&j, !!bsf->par_in->extradata) ? 0 : j.error;
}

static int trace_headers(AVBSFContext *bsf, AVPacket *pkt)
{
    TraceHeadersContext *s = bsf->priv_data;
    ViveCBSJob j = { bsf, pkt, &s->cbc, &s->cbc, &s->fragment, AVERROR(EINVAL) };
    return vive_cbs_trace_packet((uintptr_t)&j) ? 0 : j.error;
}
