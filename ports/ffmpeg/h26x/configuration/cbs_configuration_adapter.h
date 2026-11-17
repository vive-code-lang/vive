/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <cbs_configuration_call.h>

static FFViveNALConfig *cfg_job(uint64_t h)
{
    return (FFViveNALConfig *)(uintptr_t)h;
}

bool ff_vive_cfg_mark(uint64_t h)
{
    cfg_job(h)->common->mp4 = 1;
    return true;
}

bool ff_vive_cfg_width(uint64_t h, uint64_t width)
{
    cfg_job(h)->common->nal_length_size = width;
    return true;
}

bool ff_vive_cfg_split(uint64_t h, uint64_t at, uint64_t size, uint64_t width,
                       uint64_t prefixed, uint64_t *status)
{
    FFViveNALConfig *j = cfg_job(h);
    int flags = H2645_FLAG_SMALL_PADDING | H2645_FLAG_USE_REF | (prefixed ? H2645_FLAG_IS_NALFF : 0);
    *status = ff_h2645_packet_split(&j->common->read_packet, j->frag->data + at, size,
                                    j->ctx->log_ctx, width, j->ctx->codec->codec_id, flags);
    return true;
}

bool ff_vive_cfg_add(uint64_t h, uint64_t *status)
{
    FFViveNALConfig *j = cfg_job(h);
    *status = ff_cbs_h2645_fragment_add_nals(j->ctx, j->frag, &j->common->read_packet);
    return true;
}

bool ff_vive_cfg_version(uint64_t h, uint64_t version)
{
    FFViveNALConfig *j = cfg_job(h);
    av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Invalid %s header: first byte %u.\n",
           j->codec ? "HVCC" : "AVCC", (unsigned)version);
    return true;
}

bool ff_vive_cfg_array(uint64_t h, uint64_t i, uint64_t count, uint64_t kind)
{
    FFViveNALConfig *j = cfg_job(h);
    if (!j->codec)
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Failed to split AVCC %s array.\n", i ? "PPS" : "SPS");
    else
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Failed to split %s array %d (%d NAL units of type %d).\n",
               j->codec == 1 ? "HVCC" : "VVCC", (int)i, (int)count, (int)kind);
    return true;
}

bool ff_vive_cfg_remaining(uint64_t h, uint64_t count)
{
    av_log(cfg_job(h)->ctx->log_ctx, AV_LOG_WARNING, "%u bytes left at end of AVCC header.\n", (unsigned)count);
    return true;
}
