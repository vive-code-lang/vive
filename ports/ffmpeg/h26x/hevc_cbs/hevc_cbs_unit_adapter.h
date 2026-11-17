/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_cbs.h>

typedef struct HCBSUnit {
    CodedBitstreamContext *ctx;
    CodedBitstreamUnit *unit;
    const H265RawSliceHeader *discard_header;
    GetBitContext in;
    PutBitContext *out;
} HCBSUnit;

static HCBSUnit *hcbs_job(uint64_t handle)
{
    return (HCBSUnit *)(uintptr_t)handle;
}

bool ff_vive_hcbs_open(uint64_t h, uint64_t *result, uint64_t *header)
{
    HCBSUnit *j = hcbs_job(h);
    int status = init_get_bits(&j->in, j->unit->data, 8 * j->unit->data_size);
    *result = status;
    *header = status >= 0 && j->unit->data_size >= 2 ? AV_RB16(j->unit->data) : 0;
    return true;
}

bool ff_vive_hcbs_alloc(uint64_t h, uint64_t *result)
{
    HCBSUnit *j = hcbs_job(h);
    *result = ff_cbs_alloc_unit_content(j->ctx, j->unit);
    return true;
}

#define HCBS_SYNTAX(adapter, name, ...) \
    static int hcbs_##adapter(HCBSUnit *j) \
    { \
        return j->out ? cbs_h265_write_##name(j->ctx, j->out, __VA_ARGS__) \
                      : cbs_h265_read_##name(j->ctx, &j->in, __VA_ARGS__); \
    }
HCBS_SYNTAX(vps, vps, j->unit->content)
HCBS_SYNTAX(sps, sps, j->unit->content)
HCBS_SYNTAX(pps, pps, j->unit->content)
HCBS_SYNTAX(slice, slice_segment_header, &((H265RawSlice *)j->unit->content)->header)
HCBS_SYNTAX(aud, aud, j->unit->content)
HCBS_SYNTAX(filler, filler, j->unit->content)
HCBS_SYNTAX(prefix_sei, sei, j->unit->content, 1)
HCBS_SYNTAX(suffix_sei, sei, j->unit->content, 0)
#undef HCBS_SYNTAX

bool ff_vive_hcbs_syntax(uint64_t h, uint64_t form, uint64_t *result)
{
    static int (*const syntax[])(HCBSUnit *) = {
        hcbs_vps, hcbs_sps, hcbs_pps, hcbs_slice, hcbs_aud, hcbs_filler, hcbs_prefix_sei, hcbs_suffix_sei,
    };
    *result = syntax[form](hcbs_job(h));
    return true;
}

/* All three arrays hold RefStruct pointers. Read typed pointer slots through
 * memcpy, as the RefStruct API itself does, to preserve C aliasing rules. */
typedef struct HCBSParam {
    size_t id, table, active, count;
} HCBSParam;

#define HCBS_PARAM(type, field, id) { offsetof(type, id), offsetof(CodedBitstreamH265Context, field), \
    offsetof(CodedBitstreamH265Context, active_##field), FF_ARRAY_ELEMS(((CodedBitstreamH265Context *)0)->field) }
static const HCBSParam hcbs_params[] = {
    HCBS_PARAM(H265RawVPS, vps, vps_video_parameter_set_id),
    HCBS_PARAM(H265RawSPS, sps, sps_seq_parameter_set_id),
    HCBS_PARAM(H265RawPPS, pps, pps_pic_parameter_set_id),
};
#undef HCBS_PARAM

static void *hcbs_param_slot(HCBSUnit *j, unsigned family, size_t id)
{
    return (char *)j->ctx->priv_data + hcbs_params[family].table + id * sizeof(void *);
}

static void *hcbs_active_slot(HCBSUnit *j, unsigned family)
{
    return (char *)j->ctx->priv_data + hcbs_params[family].active;
}

bool ff_vive_hcbs_id(uint64_t h, uint64_t family, uint64_t *id)
{
    *id = ((const uint8_t *)hcbs_job(h)->unit->content)[hcbs_params[family].id];
    return true;
}

bool ff_vive_hcbs_retain(uint64_t h, uint64_t *result)
{
    HCBSUnit *j = hcbs_job(h);
    *result = ff_cbs_make_unit_refcounted(j->ctx, j->unit);
    return true;
}

bool ff_vive_hcbs_active(uint64_t h, uint64_t family, uint64_t id, uint64_t *same)
{
    HCBSUnit *j = hcbs_job(h);
    const void *slot, *active;
    memcpy(&slot, hcbs_param_slot(j, family, id), sizeof(slot));
    memcpy(&active, hcbs_active_slot(j, family), sizeof(active));
    *same = slot == active;
    return true;
}

bool ff_vive_hcbs_clear(uint64_t h, uint64_t family)
{
    const void *none = NULL;
    memcpy(hcbs_active_slot(hcbs_job(h), family), &none, sizeof(none));
    return true;
}

bool ff_vive_hcbs_install(uint64_t h, uint64_t family, uint64_t id)
{
    HCBSUnit *j = hcbs_job(h);
    av_assert0(j->unit->content_ref);
    av_refstruct_replace(hcbs_param_slot(j, family, id), j->unit->content_ref);
    return true;
}

bool ff_vive_hcbs_remaining(uint64_t h, uint64_t *more, uint64_t *position, uint64_t *size)
{
    HCBSUnit *j = hcbs_job(h);
    *more = ff_cbs_h2645_read_more_rbsp_data(&j->in);
    *position = get_bits_count(&j->in);
    *size = j->unit->data_size;
    return true;
}

bool ff_vive_hcbs_size(uint64_t h, uint64_t size)
{
    H265RawSlice *s = hcbs_job(h)->unit->content;
    s->data_size = size;
    return true;
}

bool ff_vive_hcbs_retain_data(uint64_t h)
{
    CodedBitstreamUnit *u = hcbs_job(h)->unit;
    H265RawSlice *s = u->content;
    s->data_ref = av_buffer_ref(u->data_ref);
    return s->data_ref != NULL;
}

bool ff_vive_hcbs_start(uint64_t h, uint64_t offset, uint64_t bit)
{
    CodedBitstreamUnit *u = hcbs_job(h)->unit;
    H265RawSlice *s = u->content;
    s->data = u->data + offset;
    s->data_bit_start = bit;
    return true;
}

bool ff_vive_hcbs_has_payload(uint64_t h, uint64_t *present)
{
    const H265RawSlice *s = hcbs_job(h)->unit->content;
    *present = s->data != NULL;
    return true;
}

bool ff_vive_hcbs_output(uint64_t h, uint64_t *result)
{
    HCBSUnit *j = hcbs_job(h);
    H265RawSlice *s = j->unit->content;
    *result = ff_cbs_h2645_write_slice_data(j->ctx, j->out, s->data, s->data_size, s->data_bit_start);
    return true;
}

bool ff_vive_hcbs_unknown(uint64_t h)
{
    HCBSUnit *j = hcbs_job(h);
    av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Write unimplemented for NAL unit type %"PRIu32".\n", j->unit->type);
    return true;
}

bool ff_vive_hcbs_slice_type(uint64_t h, uint64_t *type)
{
    const H265RawSliceHeader *s = hcbs_job(h)->discard_header;
    if (!s)
        return false;
    *type = s->slice_type;
    return true;
}

bool ff_vive_hcbs_missing(uint64_t h)
{
    av_log(hcbs_job(h)->ctx->log_ctx, AV_LOG_WARNING, "h265 slice header is null, missing decompose?\n");
    return true;
}

bool ff_vive_hcbs_uninit(uint64_t h)
{
    CodedBitstreamH265Context *priv = hcbs_job(h)->ctx->priv_data;
    ff_h2645_packet_uninit(&priv->common.read_packet);
    return true;
}

bool ff_vive_hcbs_capacity(uint64_t h, uint64_t family, uint64_t *count)
{
    *count = hcbs_params[family].count;
    return true;
}

bool ff_vive_hcbs_release(uint64_t h, uint64_t family, uint64_t id)
{
    av_refstruct_unref(hcbs_param_slot(hcbs_job(h), family, id));
    return true;
}

static int hcbs_unit(HCBSUnit *j)
{
    uint64_t form, result;
    vive_hevc_cbs_form(j->unit->type, &form);
    if (!vive_hevc_cbs_unit((uintptr_t)j, form, !!j->out,
                            j->out ? AVERROR_PATCHWELCOME : AVERROR(ENOSYS),
                            AVERROR(EAGAIN), AVERROR_INVALIDDATA, AVERROR(ENOMEM), &result))
        return AVERROR_BUG;
    return (int)(int64_t)result;
}

static int cbs_h265_read_nal_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit)
{
    HCBSUnit j = { .ctx = ctx, .unit = unit };
    return hcbs_unit(&j);
}

static int cbs_h265_write_nal_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit, PutBitContext *out)
{
    HCBSUnit j = { .ctx = ctx, .unit = unit, .out = out };
    return hcbs_unit(&j);
}

static int cbs_h265_discarded_nal_unit(CodedBitstreamContext *ctx, const CodedBitstreamUnit *unit,
                                       enum AVDiscard skip)
{
    HCBSUnit j = { .ctx = ctx, .discard_header = unit->content };
    uint64_t discard;
    vive_hevc_cbs_discard((uintptr_t)&j, unit->type, (int64_t)(int)skip, &discard);
    return discard;
}

static av_cold void cbs_h265_flush(CodedBitstreamContext *ctx)
{
    HCBSUnit j = { .ctx = ctx };
    vive_hevc_cbs_cleanup((uintptr_t)&j, 0);
}

static av_cold void cbs_h265_close(CodedBitstreamContext *ctx)
{
    HCBSUnit j = { .ctx = ctx };
    vive_hevc_cbs_cleanup((uintptr_t)&j, 1);
}
