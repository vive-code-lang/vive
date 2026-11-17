/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_cbs.h>

typedef struct VVCSUnit {
    CodedBitstreamContext *ctx;
    CodedBitstreamUnit *unit;
    GetBitContext bits;
    PutBitContext *out;
} VVCSUnit;

static VVCSUnit *vvcs(uint64_t h) { return (VVCSUnit *)(uintptr_t)h; }
static CodedBitstreamH266Context *vvcs_state(uint64_t h) { return vvcs(h)->ctx->priv_data; }

bool ff_vive_vvcs_open_bits(uint64_t h, uint64_t *status)
{
    VVCSUnit *j = vvcs(h);
    *status = init_get_bits8(&j->bits, j->unit->data, j->unit->data_size);
    return true;
}
bool ff_vive_vvcs_allocate_content(uint64_t h, uint64_t *status)
{
    VVCSUnit *j = vvcs(h);
    *status = ff_cbs_alloc_unit_content(j->ctx, j->unit);
    return true;
}

/* The syntax template has typed entry points. Only APS and SEI take the
 * prefix argument, and the slice syntax operates on its nested header. */
typedef int (*VVCSSyntax)(VVCSUnit *j, int prefix);
#define VVCS_RW(name, ...) \
static int vvcs_read_ ## name(VVCSUnit *j, int prefix) \
{ return cbs_h266_read_ ## name(j->ctx, &j->bits, __VA_ARGS__); } \
static int vvcs_write_ ## name(VVCSUnit *j, int prefix) \
{ return cbs_h266_write_ ## name(j->ctx, j->out, __VA_ARGS__); }
VVCS_RW(slice_header, &((H266RawSlice *)j->unit->content)->header)
VVCS_RW(opi, j->unit->content)
VVCS_RW(dci, j->unit->content)
VVCS_RW(vps, j->unit->content)
VVCS_RW(sps, j->unit->content)
VVCS_RW(pps, j->unit->content)
VVCS_RW(aps, j->unit->content, prefix)
VVCS_RW(ph, j->unit->content)
VVCS_RW(aud, j->unit->content)
VVCS_RW(sei, j->unit->content, prefix)
#undef VVCS_RW

bool ff_vive_vvcs_syntax(uint64_t h, uint64_t family, uint64_t prefix,
                          uint64_t writing, uint64_t *status)
{
#define VVCS_PAIR(name) { vvcs_read_ ## name, vvcs_write_ ## name }
    static const VVCSSyntax handlers[][2] = {
        VVCS_PAIR(slice_header), VVCS_PAIR(opi), VVCS_PAIR(dci), VVCS_PAIR(vps), VVCS_PAIR(sps),
        VVCS_PAIR(pps), VVCS_PAIR(aps), VVCS_PAIR(ph), VVCS_PAIR(aud), VVCS_PAIR(sei),
    };
#undef VVCS_PAIR
    *status = handlers[family][writing](vvcs(h), prefix);
    return true;
}
bool ff_vive_vvcs_unimplemented_write(uint64_t h)
{
    av_log(vvcs(h)->ctx->log_ctx, AV_LOG_ERROR, "Write unimplemented for NAL unit type %"PRIu32".\n",
           vvcs(h)->unit->type);
    return true;
}
bool ff_vive_vvcs_acquire(uint64_t h, uint64_t *status)
{
    VVCSUnit *j = vvcs(h);
    *status = ff_cbs_make_unit_refcounted(j->ctx, j->unit);
    return true;
}
bool ff_vive_vvcs_parameter_id(uint64_t h, uint64_t bank, uint64_t *id)
{
    void *p = vvcs(h)->unit->content;
    switch (bank) {
    case 0: *id = ((H266RawVPS *)p)->vps_video_parameter_set_id; break;
    case 1: *id = ((H266RawSPS *)p)->sps_seq_parameter_set_id; break;
    default: *id = ((H266RawPPS *)p)->pps_pic_parameter_set_id; break;
    }
    return true;
}
bool ff_vive_vvcs_sps_changed(uint64_t h, uint64_t id, uint64_t *changed)
{
    H266RawSPS *old = vvcs_state(h)->sps[id];
    *changed = old && memcmp(old, vvcs(h)->unit->content_ref, sizeof(*old));
    return true;
}
bool ff_vive_vvcs_pps_parent(uint64_t h, uint64_t i, uint64_t *parent)
{
    const H266RawPPS *pps = vvcs_state(h)->pps[i];
    *parent = pps ? pps->pps_seq_parameter_set_id : UINT64_MAX;
    return true;
}
static void *vvcs_parameter_slot(uint64_t h, uint64_t bank, uint64_t id)
{
    CodedBitstreamH266Context *s = vvcs_state(h);
    switch (bank) {
    case 0: return &s->vps[id];
    case 1: return &s->sps[id];
    default: return &s->pps[id];
    }
}
bool ff_vive_vvcs_drop_parameter(uint64_t h, uint64_t bank, uint64_t id)
{
    av_refstruct_unref(vvcs_parameter_slot(h, bank, id));
    return true;
}
bool ff_vive_vvcs_store_parameter(uint64_t h, uint64_t bank, uint64_t id)
{
    av_refstruct_replace(vvcs_parameter_slot(h, bank, id), vvcs(h)->unit->content_ref);
    return true;
}
bool ff_vive_vvcs_store_picture(uint64_t h, uint64_t embedded)
{
    CodedBitstreamH266Context *s = vvcs_state(h);
    void *owner = vvcs(h)->unit->content_ref;
    av_refstruct_replace(&s->ph_ref, owner);
    void *content = vvcs(h)->unit->content;
    s->ph = embedded ? &((H266RawSlice *)content)->header.sh_picture_header
                     : &((H266RawPH *)content)->ph_picture_header;
    return true;
}
bool ff_vive_vvcs_slice_flags(uint64_t h, uint64_t *embedded, uint64_t *has_data)
{
    H266RawSlice *slice = vvcs(h)->unit->content;
    *embedded = slice->header.sh_picture_header_in_slice_header_flag;
    *has_data = slice->data != NULL;
    return true;
}
bool ff_vive_vvcs_more_data(uint64_t h, uint64_t *more)
{
    *more = ff_cbs_h2645_read_more_rbsp_data(&vvcs(h)->bits);
    return true;
}
bool ff_vive_vvcs_position(uint64_t h, uint64_t *position)
{
    *position = get_bits_count(&vvcs(h)->bits);
    return true;
}
bool ff_vive_vvcs_retain_picture(uint64_t h)
{
    H266RawSlice *slice = vvcs(h)->unit->content;
    slice->ph_ref = av_refstruct_ref(vvcs_state(h)->ph_ref);
    return true;
}
bool ff_vive_vvcs_attach_picture(uint64_t h, uint64_t *pps)
{
    CodedBitstreamH266Context *s = vvcs_state(h);
    H266RawSlice *slice = vvcs(h)->unit->content;
    slice->ph = s->ph;
    *pps = slice->ph->ph_pic_parameter_set_id;
    return true;
}
bool ff_vive_vvcs_attach_pps(uint64_t h, uint64_t id, uint64_t *sps)
{
    H266RawSlice *slice = vvcs(h)->unit->content;
    slice->pps = av_refstruct_ref(vvcs_state(h)->pps[id]);
    *sps = slice->pps->pps_seq_parameter_set_id;
    return true;
}
bool ff_vive_vvcs_attach_sps(uint64_t h, uint64_t id)
{
    H266RawSlice *slice = vvcs(h)->unit->content;
    slice->sps = av_refstruct_ref(vvcs_state(h)->sps[id]);
    return true;
}
bool ff_vive_vvcs_slice_sizes(uint64_t h, uint64_t header, uint64_t payload)
{
    H266RawSlice *slice = vvcs(h)->unit->content;
    slice->header_size = header;
    slice->data_size = payload;
    return true;
}
bool ff_vive_vvcs_retain_data(uint64_t h)
{
    H266RawSlice *slice = vvcs(h)->unit->content;
    slice->data_ref = av_buffer_ref(vvcs(h)->unit->data_ref);
    return slice->data_ref != NULL;
}
bool ff_vive_vvcs_payload_at(uint64_t h, uint64_t at, uint64_t bit)
{
    H266RawSlice *slice = vvcs(h)->unit->content;
    slice->data = vvcs(h)->unit->data + at;
    slice->data_bit_start = bit;
    return true;
}
bool ff_vive_vvcs_write_data(uint64_t h, uint64_t *status)
{
    VVCSUnit *j = vvcs(h);
    H266RawSlice *slice = j->unit->content;
    *status = ff_cbs_h2645_write_slice_data(j->ctx, j->out, slice->data, slice->data_size,
                                            slice->data_bit_start);
    return true;
}
static int vvcs_run(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit, PutBitContext *out)
{
    VVCSUnit j = { .ctx = ctx, .unit = unit, .out = out };
    uint64_t family, prefix, status;
    if (!vive_vvcs_kind(unit->type, &family, &prefix) ||
        !vive_vvcs_unit((uintptr_t)&j, family, prefix, !!out, unit->data_size, VVC_MAX_PPS_COUNT,
                       AVERROR(ENOSYS), AVERROR_PATCHWELCOME, AVERROR(ENOMEM), AVERROR_INVALIDDATA, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
static int cbs_h266_read_nal_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit)
{
    return vvcs_run(ctx, unit, NULL);
}
static int cbs_h266_write_nal_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit, PutBitContext *pbc)
{
    return vvcs_run(ctx, unit, pbc);
}
bool ff_vive_vvcs_clear_picture(uint64_t h)
{
    CodedBitstreamH266Context *s = vvcs_state(h);
    av_refstruct_unref(&s->ph_ref);
    s->ph = NULL;
    return true;
}
bool ff_vive_vvcs_close_rbsp(uint64_t h)
{
    ff_h2645_packet_uninit(&vvcs_state(h)->common.read_packet);
    return true;
}
static void vvcs_reset(CodedBitstreamContext *ctx, int close)
{
    VVCSUnit j = { .ctx = ctx };
    vive_vvcs_reset((uintptr_t)&j, VVC_MAX_VPS_COUNT, VVC_MAX_SPS_COUNT, VVC_MAX_PPS_COUNT, close);
}
static av_cold void cbs_h266_flush(CodedBitstreamContext *ctx) { vvcs_reset(ctx, 0); }
static av_cold void cbs_h266_close(CodedBitstreamContext *ctx) { vvcs_reset(ctx, 1); }

bool ff_vive_vvcs_drop_slice_data(uint64_t object)
{
    av_buffer_unref(&((H266RawSlice *)(uintptr_t)object)->data_ref);
    return true;
}
bool ff_vive_vvcs_drop_slice_ref(uint64_t object, uint64_t index)
{
    H266RawSlice *slice = (H266RawSlice *)(uintptr_t)object;
    void *fields[] = { &slice->sps, &slice->pps, &slice->ph_ref };
    av_refstruct_unref(fields[index]);
    return true;
}
bool ff_vive_vvcs_free_messages(uint64_t object)
{
    ff_cbs_sei_free_message_list(&((H266RawSEI *)(uintptr_t)object)->message_list);
    return true;
}
static void cbs_h266_free_slice(AVRefStructOpaque unused, void *object)
{
    vive_vvcs_free_unit((uintptr_t)object, 1);
}
static void cbs_h266_free_sei(AVRefStructOpaque unused, void *object)
{
    vive_vvcs_free_unit((uintptr_t)object, 0);
}
