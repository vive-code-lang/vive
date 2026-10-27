/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg h264_mp4toannexb.c, Copyright (c) 2007 Benoit Fouet. */
#ifdef VIVE_ANNEXB_LOCAL
#include VIVE_ANNEXB_LOCAL
#else
#include "annexb_vive.h"
#endif

typedef struct AnnexUpdate {
    uint8_t *replacement;
    unsigned capacity;
    size_t offset, size;
} AnnexUpdate;

typedef struct AnnexSlot {
    uint8_t **data;
    int *size;
    unsigned *capacity;
} AnnexSlot;

static AnnexSlot annex_slot(H264BSFContext *s, unsigned part)
{
    return part ? (AnnexSlot){ &s->pps, &s->pps_size, &s->pps_buf_size } :
                  (AnnexSlot){ &s->sps, &s->sps_size, &s->sps_buf_size };
}

typedef struct AnnexJob {
    AVBSFContext *ctx;
    AVPacket *input, *output;
    const uint8_t *config;
    size_t config_size;
    uint8_t *building;
    AnnexUpdate sets[2];
} AnnexJob;

static AnnexJob *annex_job(uint64_t handle)
{
    return (AnnexJob *)(uintptr_t)handle;
}

static unsigned annex_state(const H264BSFContext *s)
{
    return s->new_idr | s->idr_sps_seen << 1 | s->idr_pps_seen << 2;
}

static void set_state(H264BSFContext *s, unsigned state)
{
    s->new_idr = state & 1;
    s->idr_sps_seen = (state >> 1) & 1;
    s->idr_pps_seen = (state >> 2) & 1;
}

bool ff_vive_annexb_grow(uint64_t raw, uint64_t at, uint64_t size, uint64_t used, uint64_t *rc)
{
    AnnexJob *j = annex_job(raw);
    uint64_t copied;
    int ret = av_reallocp(&j->building, used + 4 + size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (ret >= 0 &&
        !vive_annexb_config_unit(j->config + at, size, j->building + used, 4 + size, &copied))
        ret = AVERROR_BUG;
    *rc = ret;
    return true;
}

bool ff_vive_annexb_config_parse(uint64_t raw, uint64_t *width, uint64_t *split,
                                 uint64_t *size, uint64_t *rc)
{
    AnnexJob *j = annex_job(raw);
    if (!vive_annexb_config(j->config, j->config_size, raw, width, split, size, rc)) {
        if (j->config_size < 7)
            av_log(j->ctx, AV_LOG_ERROR, "Invalid extradata size: %zu\n", j->config_size);
        else
            av_log(j->ctx, AV_LOG_ERROR, "Global extradata truncated, corrupted stream or invalid MP4/AVCC bitstream\n");
        *width = *split = *size = 0;
        *rc = AVERROR_INVALIDDATA;
    } else if (!*rc && j->building)
        memset(j->building + *size, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    return true;
}

bool ff_vive_annexb_config_set(uint64_t raw, uint64_t part, uint64_t at, uint64_t size, uint64_t *rc)
{
    AnnexJob *j = annex_job(raw);
    H264BSFContext *s = j->ctx->priv_data;
    AnnexUpdate *change = &j->sets[part];
    AnnexSlot slot = annex_slot(s, part);
    *rc = 0;
    if (!size) {
        av_log(j->ctx, AV_LOG_WARNING, "Warning: %s NALU missing or invalid. The resulting stream may not play.\n",
               part ? "PPS" : "SPS");
        return true;
    }
    /* Reuse a sufficiently large slot at commit. If it must grow, hold the new
     * allocation separately so a later failed PPS cannot invalidate the SPS. */
    int reuse = size <= *slot.capacity && *slot.data;
    unsigned capacity = reuse ? *slot.capacity : 0;
    uint8_t *fresh = av_fast_realloc(reuse ? *slot.data : NULL, &capacity, size);
    if (!fresh) {
        *rc = AVERROR(ENOMEM);
        return true;
    }
    change->replacement = reuse ? NULL : fresh;
    change->capacity = capacity;
    change->offset = at;
    change->size = size;
    return true;
}

bool ff_vive_annexb_config_drop(uint64_t raw)
{
    AnnexJob *j = annex_job(raw);
    av_freep(&j->sets[0].replacement);
    av_freep(&j->sets[1].replacement);
    av_freep(&j->building);
    return true;
}

bool ff_vive_annexb_config_publish(uint64_t raw, uint64_t size, uint64_t width)
{
    AnnexJob *j = annex_job(raw);
    H264BSFContext *s = j->ctx->priv_data;
    for (unsigned part = 0; part < 2; ++part) {
        AnnexUpdate *change = &j->sets[part];
        if (change->size) {
            AnnexSlot slot = annex_slot(s, part);
            if (change->replacement) {
                av_freep(slot.data);
                *slot.data = change->replacement;
                change->replacement = NULL;
            }
            *slot.capacity = change->capacity;
            *slot.size = change->size;
            memcpy(*slot.data, j->building + change->offset, change->size);
        }
    }
    av_freep(&j->ctx->par_out->extradata);
    j->ctx->par_out->extradata = j->building;
    j->ctx->par_out->extradata_size = size;
    j->building = NULL;
    s->length_size = width;
    s->extradata_parsed = 1;
    set_state(s, 1);
    return true;
}

static int annex_install(AnnexJob *j, const uint8_t *data, size_t size)
{
    uint64_t rc;
    j->config = data;
    j->config_size = size;
    return vive_annexb_install((uintptr_t)j, &rc) ? (int)(int64_t)rc : AVERROR_BUG;
}

static int h264_mp4toannexb_init(AVBSFContext *ctx)
{
    AnnexJob job = { .ctx = ctx };
    uint64_t existing;
    if (!vive_annexb_existing(ctx->par_in->extradata, ctx->par_in->extradata_size, &existing))
        return AVERROR_BUG;
    if (existing) {
        av_log(ctx, AV_LOG_VERBOSE, "The input looks like it is Annex B already\n");
        return 0;
    }
    return annex_install(&job, ctx->par_in->extradata, ctx->par_in->extradata_size);
}

bool ff_vive_annexb_save(uint64_t raw, uint64_t kind, uint64_t first, uint64_t at, uint64_t size)
{
    AnnexJob *j = annex_job(raw);
    H264BSFContext *s = j->ctx->priv_data;
    AnnexSlot slot = annex_slot(s, kind == H264_NAL_PPS);
    size_t offset = first ? 0 : *slot.size;
    uint8_t *fresh = av_fast_realloc(*slot.data, slot.capacity, offset + 4 + size);
    /* FFmpeg's filter_ps keeps processing when an in-band cache allocation fails. */
    if (fresh) {
        AV_WB32(fresh + offset, 1);
        memcpy(fresh + offset + 4, j->input->data + at, size);
        *slot.data = fresh;
        *slot.size = offset + 4 + size;
    }
    return true;
}

bool ff_vive_annexb_warn(uint64_t raw, uint64_t which)
{
    av_log(annex_job(raw)->ctx, AV_LOG_WARNING,
           "%s not present in the stream, nor in AVCC, stream may be unreadable\n", which == 1 ? "SPS" : "PPS");
    return true;
}

bool ff_vive_annexb_receive(uint64_t raw, uint64_t *rc)
{
    AnnexJob *j = annex_job(raw);
    *rc = ff_bsf_get_packet(j->ctx, &j->input);
    return true;
}

bool ff_vive_annexb_prepare(uint64_t raw, uint64_t *parsed, uint64_t *rc)
{
    AnnexJob *j = annex_job(raw);
    H264BSFContext *s = j->ctx->priv_data;
    size_t size;
    const uint8_t *extra = av_packet_get_side_data(j->input, AV_PKT_DATA_NEW_EXTRADATA, &size);
    *rc = 0;
    if (size && extra[0] == 1) {
        int ret = annex_install(j, extra, size);
        if (ret < 0)
            *rc = ret;
        else
            av_packet_side_data_remove(j->input->side_data, &j->input->side_data_elems, AV_PKT_DATA_NEW_EXTRADATA);
    }
    *parsed = s->extradata_parsed;
    return true;
}

bool ff_vive_annexb_forward(uint64_t raw)
{
    AnnexJob *j = annex_job(raw);
    av_packet_move_ref(j->output, j->input);
    return true;
}

static bool annex_walk(AnnexJob *j, int emit, uint64_t *size, uint64_t *state)
{
    H264BSFContext *s = j->ctx->priv_data;
    return vive_annexb_walk(j->input->data, j->input->size, s->sps, s->sps_size, s->pps, s->pps_size,
                            emit ? j->output->data : NULL, emit ? j->output->size : 0,
                            s->length_size, annex_state(s), emit, (uintptr_t)j, size, state);
}

bool ff_vive_annexb_measure(uint64_t raw, uint64_t *size, uint64_t *rc)
{
    AnnexJob *j = annex_job(raw);
    H264BSFContext *s = j->ctx->priv_data;
    uint64_t changed, state;
    *size = 0;
    *rc = vive_annexb_plan(j->input->data, j->input->size, s->length_size, raw,
                           annex_state(s), s->sps_size, s->pps_size, &changed, size) &&
          (!changed || annex_walk(j, 0, size, &state)) &&
          *size <= INT_MAX - AV_INPUT_BUFFER_PADDING_SIZE
          ? 0 : AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_annexb_allocate(uint64_t raw, uint64_t size, uint64_t *rc)
{
    *rc = av_new_packet(annex_job(raw)->output, size);
    return true;
}

bool ff_vive_annexb_render(uint64_t raw, uint64_t *rc)
{
    AnnexJob *j = annex_job(raw);
    uint64_t size, state;
    if (annex_walk(j, 1, &size, &state)) {
        set_state(j->ctx->priv_data, state);
        *rc = 0;
    } else
        *rc = AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_annexb_props(uint64_t raw, uint64_t *rc)
{
    AnnexJob *j = annex_job(raw);
    *rc = av_packet_copy_props(j->output, j->input);
    return true;
}

bool ff_vive_annexb_free(uint64_t raw)
{
    av_packet_free(&annex_job(raw)->input);
    return true;
}

bool ff_vive_annexb_unref(uint64_t raw)
{
    av_packet_unref(annex_job(raw)->output);
    return true;
}

static int h264_mp4toannexb_filter(AVBSFContext *ctx, AVPacket *pkt)
{
    AnnexJob job = { .ctx = ctx, .output = pkt };
    uint64_t status;
    return vive_annexb_filter((uintptr_t)&job, &status) ? (int)(int64_t)status : AVERROR_BUG;
}

bool ff_vive_annexb_release_set(uint64_t raw, uint64_t part)
{
    H264BSFContext *s = ((AVBSFContext *)(uintptr_t)raw)->priv_data;
    av_freep(annex_slot(s, part).data);
    return true;
}

static void h264_mp4toannexb_close(AVBSFContext *ctx)
{
    uint64_t done;
    av_assert0(vive_annexb_close((uintptr_t)ctx, &done));
}

static void h264_mp4toannexb_flush(AVBSFContext *ctx)
{
    H264BSFContext *s = ctx->priv_data;
    uint64_t state;
    av_assert0(vive_annexb_reset(s->extradata_parsed, &state));
    set_state(s, state);
}
