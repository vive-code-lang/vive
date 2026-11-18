/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mat.h"

typedef struct SpdifMatState {
    AVFormatContext *format;
    IEC61937Context *mux;
    uint8_t *buffers[2];
} SpdifMatState;

static inline SpdifMatState *spdif_mat_state(uint64_t job)
{
    return (SpdifMatState *)(uintptr_t)job;
}

bool ff_vive_mat_major(uint64_t job, uint64_t samples)
{
    SpdifMatState *m = spdif_mat_state(job);
    m->mux->truehd_samples_per_frame = samples;
    av_log(m->format, AV_LOG_TRACE, "TrueHD samples per frame: %d\n", m->mux->truehd_samples_per_frame);
    return true;
}

bool ff_vive_mat_clock(uint64_t job, uint64_t *samples, uint64_t *previous, uint64_t *size)
{
    IEC61937Context *ctx = spdif_mat_state(job)->mux;
    *samples = ctx->truehd_samples_per_frame;
    *previous = ctx->truehd_prev_time;
    *size = ctx->truehd_prev_size;
    return true;
}

bool ff_vive_mat_timing(uint64_t job, uint64_t samples, uint64_t bytes)
{
    av_log(spdif_mat_state(job)->format, AV_LOG_TRACE, "delta_samples: %"PRIu16", delta_bytes: %d\n",
           (uint16_t)samples, (int)bytes);
    return true;
}

bool ff_vive_mat_unusual(uint64_t job, uint64_t stamp)
{
    SpdifMatState *m = spdif_mat_state(job);
    avpriv_request_sample(m->format, "Unusual frame timing: %"PRIu16" => %"PRIu16", %d samples/frame",
                          m->mux->truehd_prev_time, (uint16_t)stamp, m->mux->truehd_samples_per_frame);
    return true;
}

bool ff_vive_mat_position(uint64_t job, uint64_t *filled)
{
    *filled = spdif_mat_state(job)->mux->hd_buf_filled;
    return true;
}

bool ff_vive_mat_rollover(uint64_t job, uint64_t previous)
{
    SpdifMatState *m = spdif_mat_state(job);
    m->mux->out_buf = m->buffers[previous];
    m->mux->hd_buf_idx ^= 1;
    return true;
}

bool ff_vive_mat_inserted(uint64_t job, uint64_t bytes, uint64_t stamp, uint64_t filled)
{
    SpdifMatState *m = spdif_mat_state(job);
    IEC61937Context *ctx = m->mux;
    ctx->hd_buf_filled = filled;
    ctx->truehd_prev_size = (int)bytes;
    ctx->truehd_prev_time = stamp;
    av_log(m->format, AV_LOG_TRACE, "TrueHD frame inserted, total size %d, buffer position %d\n",
           ctx->truehd_prev_size, ctx->hd_buf_filled);
    return true;
}

bool ff_vive_mat_waiting(uint64_t job)
{
    spdif_mat_state(job)->mux->pkt_offset = 0;
    return true;
}

bool ff_vive_mat_burst(uint64_t job, uint64_t type, uint64_t period, uint64_t length)
{
    IEC61937Context *ctx = spdif_mat_state(job)->mux;
    ctx->data_type = type;
    ctx->pkt_offset = period;
    ctx->out_bytes = length;
    ctx->length_code = length;
    return true;
}

static int spdif_header_truehd(AVFormatContext *s, AVPacket *pkt)
{
    IEC61937Context *ctx = s->priv_data;
    SpdifMatState state = {s, ctx, {ctx->hd_buf[ctx->hd_buf_idx], ctx->hd_buf[ctx->hd_buf_idx ^ 1]}};
    uint64_t status;
    return vive_spdif_mat_packet((uintptr_t)&state, pkt->data, FFMAX(pkt->size, 0),
                                 state.buffers[0], MAT_FRAME_SIZE, state.buffers[1], MAT_FRAME_SIZE,
                                 AVERROR_INVALIDDATA, AVERROR_BUG, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}
