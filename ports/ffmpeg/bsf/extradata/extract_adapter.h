/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <extradata_format.h>
#include <vive_extradata.h>

typedef struct ExtractExtradataContext {
    const AVClass *class;
    AV1Packet obus;
    H2645Packet nals;
    int remove;
} ExtractExtradataContext;

typedef struct {
    AVBSFContext *ctx;
    ExtractExtradataContext *s;
    AVPacket *pkt;
    uint8_t *side;
    AVBufferRef *filtered;
    size_t side_capacity, filtered_capacity;
    int status;
} ExtraJob;

static ExtraJob *extra_job(uint64_t ref)
{
    return (ExtraJob *)(uintptr_t)ref;
}

bool ff_vive_ed_obus(uint64_t ref, uint64_t *count)
{
    ExtraJob *j = extra_job(ref);
    j->status = ff_av1_packet_split(&j->s->obus, j->pkt->data, j->pkt->size, j->ctx);
    *count = j->s->obus.nb_obus;
    return j->status >= 0;
}

bool ff_vive_ed_nals(uint64_t ref, uint64_t *count)
{
    ExtraJob *j = extra_job(ref);
    j->status = ff_h2645_packet_split(&j->s->nals, j->pkt->data, j->pkt->size,
                                      j->ctx, 0, j->ctx->par_in->codec_id,
                                      H2645_FLAG_SMALL_PADDING);
    *count = j->s->nals.nb_nals;
    return j->status >= 0;
}

bool ff_vive_ed_obu(uint64_t ref, uint64_t index, uint64_t *tag, uint64_t *size)
{
    AV1OBU *unit = &extra_job(ref)->s->obus.obus[index];
    *tag = unit->type;
    *size = unit->raw_size;
    return true;
}

bool ff_vive_ed_metadata(uint64_t ref, uint64_t index, uint64_t *global)
{
    AV1OBU *unit = &extra_job(ref)->s->obus.obus[index];
    return vive_extra_metadata(unit->data, (size_t)unit->size + AV_INPUT_BUFFER_PADDING_SIZE,
                               unit->size_bits, INT_MAX - AV_INPUT_BUFFER_PADDING_SIZE * 8, global);
}

bool ff_vive_ed_nal(uint64_t ref, uint64_t index, uint64_t *tag, uint64_t *size)
{
    H2645NAL *unit = &extra_job(ref)->s->nals.nals[index];
    *tag = unit->type;
    *size = unit->raw_size;
    return true;
}

bool ff_vive_ed_skipped(uint64_t ref, uint64_t index, uint64_t *offset)
{
    const H2645NAL *unit = (const H2645NAL *)(uintptr_t)ref;
    *offset = unit->skipped_bytes_pos[index];
    return true;
}

static uint8_t *extra_target(ExtraJob *j, uint64_t target)
{
    return target == 1 ? j->side : j->filtered->data;
}

bool ff_vive_ed_lcevc(uint64_t ref, uint64_t index, uint64_t pass, uint64_t offset,
                      uint64_t *size, uint64_t *error)
{
    ExtraJob *j = extra_job(ref);
    H2645NAL *unit = &j->s->nals.nals[index];
    size_t capacity = pass == 1 ? j->side_capacity : j->filtered_capacity;
    uint8_t *dst = pass ? extra_target(j, pass) + offset : NULL;
    return vive_extra_lcevc((uintptr_t)unit, unit->raw_data, unit->raw_size,
                            unit->data, unit->size, dst, pass ? capacity - offset : 0,
                            unit->skipped_bytes, pass, size, error);
}

bool ff_vive_ed_reserve_side(uint64_t ref, uint64_t size)
{
    ExtraJob *j = extra_job(ref);
    j->side_capacity = size;
    j->side = av_malloc(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!j->side)
        j->status = AVERROR(ENOMEM);
    return j->side != NULL;
}

bool ff_vive_ed_reserve_packet(uint64_t ref, uint64_t size)
{
    ExtraJob *j = extra_job(ref);
    j->filtered_capacity = size;
    j->filtered = av_buffer_alloc(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!j->filtered) {
        j->status = AVERROR(ENOMEM);
        return false;
    }
    memset(j->filtered->data + size, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    return true;
}

bool ff_vive_ed_copy_prefix(uint64_t ref, uint64_t size)
{
    ExtraJob *j = extra_job(ref);
    memcpy(j->side, j->pkt->data, size);
    return true;
}

bool ff_vive_ed_trim(uint64_t ref, uint64_t size)
{
    AVPacket *pkt = extra_job(ref)->pkt;
    pkt->data += size;
    pkt->size -= size;
    return true;
}

bool ff_vive_ed_start_code(uint64_t ref, uint64_t target, uint64_t offset)
{
    AV_WB24(extra_target(extra_job(ref), target) + offset, 1);
    return true;
}

bool ff_vive_ed_append(uint64_t ref, uint64_t index, uint64_t target,
                       uint64_t offset, uint64_t prefix)
{
    ExtraJob *j = extra_job(ref);
    uint8_t *out = extra_target(j, target) + offset;
    if (prefix) {
        H2645NAL *unit = &j->s->nals.nals[index];
        AV_WB24(out, 1);
        memcpy(out + prefix, unit->raw_data, unit->raw_size);
    } else {
        AV1OBU *unit = &j->s->obus.obus[index];
        memcpy(out, unit->raw_data, unit->raw_size);
    }
    return true;
}

bool ff_vive_ed_replace(uint64_t ref, uint64_t size)
{
    ExtraJob *j = extra_job(ref);
    av_buffer_unref(&j->pkt->buf);
    j->pkt->buf = j->filtered;
    j->pkt->data = j->filtered->data;
    j->pkt->size = size;
    j->filtered = NULL;
    return true;
}

bool ff_vive_ed_attach(uint64_t ref, uint64_t size)
{
    ExtraJob *j = extra_job(ref);
    memset(j->side + size, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    j->status = av_packet_add_side_data(j->pkt, AV_PKT_DATA_NEW_EXTRADATA, j->side, size);
    if (j->status >= 0)
        j->side = NULL;
    return j->status >= 0;
}

bool ff_vive_ed_reject(uint64_t ref, uint64_t error)
{
    extra_job(ref)->status = error == 2 ? AVERROR_PATCHWELCOME : AVERROR_INVALIDDATA;
    return false;
}

bool ff_vive_ed_discard(uint64_t ref)
{
    ExtraJob *j = extra_job(ref);
    av_freep(&j->side);
    av_buffer_unref(&j->filtered);
    av_packet_unref(j->pkt);
    return true;
}

static int extract_extradata_filter(AVBSFContext *ctx, AVPacket *pkt)
{
    ExtractExtradataContext *s = ctx->priv_data;
    ExtraJob j = { .ctx = ctx, .pkt = pkt, .s = s };
    int ret = ff_bsf_get_packet_ref(ctx, pkt);
    if (ret < 0)
        return ret;
    if (!vive_extra_extract((uintptr_t)&j, pkt->data, pkt->size,
                            extra_family(ctx->par_in->codec_id), s->remove))
        return j.status < 0 ? j.status : AVERROR_INVALIDDATA;
    return 0;
}

static void extract_extradata_close(AVBSFContext *ctx)
{
    ExtractExtradataContext *s = ctx->priv_data;
    ff_av1_packet_uninit(&s->obus);
    ff_h2645_packet_uninit(&s->nals);
}
