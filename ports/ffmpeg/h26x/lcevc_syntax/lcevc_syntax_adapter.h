/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_lcevc_syntax.h>

/* FFmpeg owns refcounted fields, its bit cursors and callback ABI. Each syntax
 * invocation keeps its own cursor and selected process block, including
 * recursive entry from a block descriptor. */
typedef struct LCSSJob {
    CodedBitstreamContext *ctx;
    void *current;
    LCEVCProcessBlockState *state;
    GetBitContext *gb, payload, *outer;
    PutBitContext *pb, checkpoint;
    LCEVCRawProcessBlock *block;
    const LCEVCProcessBlockTypeDescriptor *desc;
    int trace, error;
} LCSSJob;

static LCSSJob *lcss_job(uint64_t h) { return (LCSSJob *)(uintptr_t)h; }
static bool lcss_ok(LCSSJob *j, int e)
{
    if (e >= 0)
        return true;
    j->error = e;
    return false;
}

typedef struct LCSSMember {
    size_t offset, size;
    const char *name;
} LCSSMember;
static const LCSSMember lcss_members[] = {
#define LCS_MEMBER(id, symbol, type, member, name) \
    [id] = { offsetof(type, member), sizeof(((type *)0)->member), #name },
#include <lcevc_syntax_members.inc>
#undef LCS_MEMBER
};

static uint32_t lcss_get(const void *p, size_t n)
{
    if (n == 1) return *(const uint8_t *)p;
    if (n == 2) return *(const uint16_t *)p;
    return *(const uint32_t *)p;
}

static void lcss_set(void *p, size_t n, uint32_t v)
{
    if (n == 1) *(uint8_t *)p = v;
    else if (n == 2) *(uint16_t *)p = v;
    else *(uint32_t *)p = v;
}

static void *lcss_address(LCSSJob *j, const LCSSMember *m)
{
    return (uint8_t *)j->current + m->offset;
}

bool ff_lcss_load(uint64_t h, uint64_t field, uint64_t *out)
{
    const LCSSMember *m = &lcss_members[field];
    *out = lcss_get(lcss_address(lcss_job(h), m), m->size);
    return true;
}

bool ff_lcss_store(uint64_t h, uint64_t field, uint64_t value)
{
    const LCSSMember *m = &lcss_members[field];
    lcss_set(lcss_address(lcss_job(h), m), m->size, value);
    return true;
}

bool ff_lcss_infer_error(uint64_t h, uint64_t field, uint64_t expected)
{
    LCSSJob *j = lcss_job(h);
    uint64_t value;
    ff_lcss_load(h, field, &value);
    av_log(j->ctx->log_ctx, AV_LOG_ERROR, "%s does not match inferred value: "
           "%"PRId64", but should be %"PRId64".\n",
           lcss_members[field].name, (int64_t)value, (int64_t)expected);
    return false;
}

static int lcss_rw_field(LCSSJob *j, const char *name, const int *subs, uint32_t *v,
                         int width, uint32_t min, uint32_t max)
{
    if (j->gb)
        return ff_cbs_read_unsigned(j->ctx, j->gb, width, name, subs, v, min, max);
    return ff_cbs_write_unsigned(j->ctx, j->pb, width, name, subs, *v, min, max);
}

static int lcss_multi_read(CodedBitstreamContext *ctx, GetBitContext *gbc,
                           const char *name, uint32_t *out)
{
    uint64_t used, value, outcome;
    CBS_TRACE_READ_START();
    int start = get_bits_count(gbc);
    if (!vive_lcss_read_mb(gbc->buffer, get_bits_bytesize(gbc, 1), start,
                           start + get_bits_left(gbc), &used, &value, &outcome))
        return AVERROR_INVALIDDATA;
    skip_bits_long(gbc, used);
    if (outcome == 1)
        av_log(ctx->log_ctx, AV_LOG_ERROR, "Invalid multi byte at %s: bitstream ended.\n", name);
    if (outcome)
        return AVERROR_INVALIDDATA;
    CBS_TRACE_READ_END_NO_SUBSCRIPTS();
    *out = value;
    return 0;
}

static int lcss_multi_write(CodedBitstreamContext *ctx, PutBitContext *pbc,
                            const char *name, uint32_t value)
{
    uint64_t packed, used, complete;
    CBS_TRACE_WRITE_START();
    if (!vive_lcss_write_mb(value, put_bits_left(pbc), &packed, &used, &complete))
        return AVERROR_INVALIDDATA;
    if (used)
        put_bits64(pbc, used, packed);
    if (!complete)
        return AVERROR(ENOSPC);
    CBS_TRACE_WRITE_END_NO_SUBSCRIPTS();
    return 0;
}

static int lcss_multi(LCSSJob *j, const char *name, uint32_t *v)
{
    return j->gb ? lcss_multi_read(j->ctx, j->gb, name, v)
                 : lcss_multi_write(j->ctx, j->pb, name, *v);
}

typedef enum LCSSCoding { LCSS_PLAIN, LCSS_RANGE, LCSS_UE, LCSS_MULTI } LCSSCoding;

static bool lcss_member(LCSSJob *j, uint64_t field, int width, uint32_t maximum,
                        LCSSCoding code, uint64_t *out)
{
    const LCSSMember *m = &lcss_members[field];
    void *p = lcss_address(j, m);
    uint32_t value = j->gb ? 0 : lcss_get(p, m->size);
    int err;
    switch (code) {
    case LCSS_MULTI:
        err = lcss_multi(j, m->name, &value);
        break;
    case LCSS_RANGE:
        err = lcss_rw_field(j, m->name, NULL, &value, width, 0, maximum);
        break;
    case LCSS_UE:
        err = j->gb ? ff_cbs_read_ue_golomb(j->ctx, j->gb, m->name, NULL, &value, 0, maximum)
                    : ff_cbs_write_ue_golomb(j->ctx, j->pb, m->name, NULL, value, 0, maximum);
        break;
    default:
        err = j->gb ? ff_cbs_read_simple_unsigned(j->ctx, j->gb, width, m->name, &value)
                    : ff_cbs_write_simple_unsigned(j->ctx, j->pb, width, m->name, value);
    }
    if (!lcss_ok(j, err))
        return false;
    if (j->gb)
        lcss_set(p, m->size, value);
    *out = lcss_get(p, m->size);
    return true;
}

bool ff_lcss_plain(uint64_t h, uint64_t f, uint64_t w, uint64_t *out)
{ return lcss_member(lcss_job(h), f, w, 0, LCSS_PLAIN, out); }
bool ff_lcss_bounded(uint64_t h, uint64_t f, uint64_t w, uint64_t max, uint64_t *out)
{ return lcss_member(lcss_job(h), f, w, max, LCSS_RANGE, out); }
bool ff_lcss_ue(uint64_t h, uint64_t f, uint64_t max, uint64_t *out)
{ return lcss_member(lcss_job(h), f, 0, max, LCSS_UE, out); }
bool ff_lcss_mb(uint64_t h, uint64_t f, uint64_t *out)
{ return lcss_member(lcss_job(h), f, 0, 0, LCSS_MULTI, out); }

bool ff_lcss_header(uint64_t h, uint64_t id)
{
    static const char *const names[] = { "Global Config", "Sequence Config", "Picture Config",
        "Encoded Data", "Additional Info", "Filler", "VUI Parameters", "Process Block", "Non IDR", "IDR" };
    ff_cbs_trace_header(lcss_job(h)->ctx, names[id]);
    return true;
}

bool ff_lcss_global_state(uint64_t h, uint64_t *present, uint64_t *planes,
                          uint64_t *transform, uint64_t *temporal)
{
    CodedBitstreamLCEVCContext *p = lcss_job(h)->ctx->priv_data;
    *present = !!p->gc;
    *planes = p->gc ? p->gc->planes_type : 0;
    *transform = p->gc ? p->gc->transform_type : 0;
    *temporal = p->gc ? p->gc->temporal_enabled_flag : 0;
    return true;
}

bool ff_lcss_picture_state(uint64_t h, uint64_t *present, uint64_t *disabled, uint64_t *temporal)
{
    CodedBitstreamLCEVCContext *p = lcss_job(h)->ctx->priv_data;
    *present = !!p->pc;
    *disabled = p->pc ? p->pc->no_enhancement_bit_flag : 0;
    *temporal = p->pc ? p->pc->temporal_signalling_present_flag : 0;
    return true;
}

bool ff_lcss_prev_dither(uint64_t h, uint64_t *out)
{
    CodedBitstreamLCEVCContext *p = lcss_job(h)->ctx->priv_data;
    *out = p->dithering_control_flag;
    return true;
}

bool ff_lcss_save_dither(uint64_t h, uint64_t value)
{
    CodedBitstreamLCEVCContext *p = lcss_job(h)->ctx->priv_data;
    p->dithering_control_flag = value;
    return true;
}

bool ff_lcss_remember(uint64_t h, uint64_t type)
{
    LCSSJob *j = lcss_job(h);
    CodedBitstreamLCEVCContext *p = j->ctx->priv_data;
    if (type == 0) av_refstruct_replace(&p->gc, j->current);
    if (type == 1) av_refstruct_replace(&p->sc, j->current);
    if (type == 2) {
        LCEVCRawPictureConfig *pc = j->current;
        av_refstruct_replace(&p->pc, pc);
        av_refstruct_replace(&pc->gc, p->gc);
    }
    if (type == 3) {
        LCEVCRawEncodedData *e = j->current;
        av_refstruct_replace(&e->sc, p->sc);
        av_refstruct_replace(&e->gc, p->gc);
        av_refstruct_replace(&e->pc, p->pc);
    }
    return true;
}

bool ff_lcss_indexed(uint64_t h, uint64_t field, uint64_t plane, uint64_t level,
                     uint64_t layer, uint64_t width)
{
    static const char *const names[] = { "qm_coefficient_0[layer_idx]", "qm_coefficient_1[layer_idx]",
        "surfaces_entropy_enabled_flag[plane_idx][level_idx][layer_idx]",
        "surfaces_rle_only_flag[plane_idx][level_idx][layer_idx]",
        "temporal_surfaces_entropy_enabled_flag[plane_idx]", "temporal_surfaces_rle_only_flag[plane_idx]" };
    LCSSJob *j = lcss_job(h);
    LCEVCRawPictureConfig *pc = j->current;
    LCEVCRawEncodedData *data = j->current;
    int subs[] = { 1, (int)layer, 0, 0 };
    uint8_t *p;
    switch (field) {
    case 0: p = &pc->qm_coefficient_0[layer]; break;
    case 1: p = &pc->qm_coefficient_1[layer]; break;
    case 2: case 3:
        subs[0] = 3; subs[1] = plane; subs[2] = level; subs[3] = layer;
        p = field == 2 ? &data->surfaces_entropy_enabled_flag[plane][level][layer]
                       : &data->surfaces_rle_only_flag[plane][level][layer];
        break;
    default:
        subs[1] = plane;
        p = field == 4 ? &data->temporal_surfaces_entropy_enabled_flag[plane]
                       : &data->temporal_surfaces_rle_only_flag[plane];
    }
    uint32_t value = j->gb ? 0 : *p;
    if (!lcss_ok(j, lcss_rw_field(j, names[field], subs, &value, width, 0, MAX_UINT_BITS(width))))
        return false;
    if (j->gb) *p = value;
    return true;
}

bool ff_lcss_position(uint64_t h, uint64_t *pos)
{
    LCSSJob *j = lcss_job(h);
    *pos = j->gb ? get_bits_count(j->gb) : put_bits_count(j->pb);
    return true;
}
bool ff_lcss_more(uint64_t h, uint64_t *more)
{ *more = ff_cbs_h2645_read_more_rbsp_data(lcss_job(h)->gb); return true; }
bool ff_lcss_block_size(uint64_t h, uint64_t *size)
{ *size = lcss_job(h)->state->payload_size; return true; }
bool ff_lcss_peek_byte(uint64_t h, uint64_t *value)
{ *value = show_bits(lcss_job(h)->gb, 8); return true; }
bool ff_lcss_filler_bytes(uint64_t h, uint64_t *value)
{ *value = ((LCEVCRawFiller *)lcss_job(h)->current)->filler_size; return true; }
bool ff_lcss_set_filler(uint64_t h, uint64_t value)
{ ((LCEVCRawFiller *)lcss_job(h)->current)->filler_size = value; return true; }
bool ff_lcss_encoded_input(uint64_t h, uint64_t header, uint64_t size)
{
    LCSSJob *j = lcss_job(h);
    LCEVCRawEncodedData *e = j->current;
    e->header_size = header;
    e->data_size = size;
    skip_bits_long(j->gb, 8 * size);
    return true;
}
bool ff_lcss_encoded_output(uint64_t h)
{
    LCSSJob *j = lcss_job(h);
    LCEVCRawEncodedData *e = j->current;
    return lcss_ok(j, ff_cbs_h2645_write_slice_data(j->ctx, j->pb, e->data, e->data_size, 0));
}

bool ff_lcss_sei(uint64_t h, uint64_t type, uint64_t size)
{
    LCSSJob *j = lcss_job(h);
    SEIRawMessage *m = &((LCEVCRawAdditionalInfo *)j->current)->sei.message;
    m->payload_type = type;
    m->payload_size = (int32_t)size;
    return lcss_ok(j, j->gb ? ff_cbs_sei_read_message(j->ctx, j->gb, m)
                            : ff_cbs_sei_write_message(j->ctx, j->pb, m));
}

bool ff_lcss_token(uint64_t h, uint64_t id, uint64_t width, uint64_t lo, uint64_t hi,
                   uint64_t input, uint64_t *out)
{
    static const char *const names[] = { "forbidden_zero_bit", "forbidden_one_bit",
        "alignment_bit_equal_to_zero", "rbsp_stop_one_bit", "rbsp_alignment_zero_bit",
        "filler_byte", "payload_size_type", "payload_type", "payload_bit_equal_to_one",
        "payload_bit_equal_to_zero" };
    LCSSJob *j = lcss_job(h);
    uint32_t v = input;
    if (!lcss_ok(j, lcss_rw_field(j, names[id], NULL, &v, width, lo, hi)))
        return false;
    *out = v;
    return true;
}

/* Variable-sized members have different ownership in the native records.
 * The Surface caller supplies the byte length and iterates the selected area. */
typedef struct LCSSArea {
    uint32_t *size;
    void **data, **ref;
} LCSSArea;

static LCSSArea lcss_area(LCSSJob *j, unsigned kind)
{
    if (kind == 0) {
        LCEVCRawSEI *s = &((LCEVCRawAdditionalInfo *)j->current)->sei;
        return (LCSSArea){ &s->payload_size, &s->payload, &s->payload_ref };
    }
    if (kind == 1) {
        LCEVCRawAdditionalInfo *a = j->current;
        return (LCSSArea){ &a->payload_size, &a->payload, &a->payload_ref };
    }
    LCEVCRawProcessBlock *b = j->block;
    return (LCSSArea){ &b->payload_size, &b->payload, &b->payload_ref };
}

bool ff_lcss_raw_area(uint64_t h, uint64_t kind, uint64_t requested, uint64_t *size)
{
    LCSSJob *j = lcss_job(h);
    void *ptr;
    if (kind == 3) {
        *size = requested;
        if (j->gb)
            j->block->extension_data = av_refstruct_allocz(*size + AV_INPUT_BUFFER_PADDING_SIZE);
        ptr = j->block->extension_data;
    } else {
        LCSSArea a = lcss_area(j, kind);
        if (j->gb) {
            *a.size = (uint32_t)requested;
            *a.ref = av_refstruct_allocz(*a.size + AV_INPUT_BUFFER_PADDING_SIZE);
            if (!*a.ref)
                return lcss_ok(j, AVERROR(ENOMEM));
            *a.data = *a.ref;
        }
        ptr = *a.data;
        *size = *a.size;
    }
    if (ptr)
        return true;
    if (j->gb)
        return lcss_ok(j, AVERROR(ENOMEM));
    av_log(j->ctx->log_ctx, AV_LOG_ERROR, "%s must be set for writing.\n",
           kind == 3 ? "current->extension_data" : "current->payload");
    return false;
}

bool ff_lcss_raw_element(uint64_t h, uint64_t kind, uint64_t index, uint64_t width)
{
    static const char *const names[] = { "reserved_sei_message_payload_byte[i]",
        "additional_info_byte[i]", "payload_byte[i]", "reserved_payload_extension_data" };
    LCSSJob *j = lcss_job(h);
    int subs[] = { 1, (int)index };
    uint8_t *data = kind == 3 ? j->block->extension_data : *lcss_area(j, kind).data;
    uint32_t v = j->gb ? 0 : data[index];
    if (!lcss_ok(j, lcss_rw_field(j, names[kind], kind == 3 ? NULL : subs, &v, width, 0, MAX_UINT_BITS(width))))
        return false;
    if (j->gb) data[index] = v;
    return true;
}

bool ff_lcss_current_block(uint64_t h, uint64_t *type, uint64_t *size, uint64_t *ext)
{
    LCEVCRawProcessBlock *b = lcss_job(h)->block;
    *type = b->payload_type;
    *size = b->payload_size;
    *ext = b->extension_bit_length;
    return true;
}
bool ff_lcss_lookup(uint64_t h, uint64_t type, uint64_t *known)
{
    LCSSJob *j = lcss_job(h);
    j->desc = ff_cbs_lcevc_process_block_find_type(j->ctx, type);
    *known = !!j->desc;
    return true;
}
bool ff_lcss_new_payload(uint64_t h)
{
    LCSSJob *j = lcss_job(h);
    return lcss_ok(j, ff_cbs_lcevc_alloc_process_block_payload(j->block, j->desc));
}
bool ff_lcss_dispatch(uint64_t h, uint64_t type, uint64_t nut, uint64_t size, uint64_t extended)
{
    LCSSJob *j = lcss_job(h);
    LCEVCProcessBlockState state = { .payload_type = type, .payload_size = size,
                                      .extension_present = extended != 0 };
    return lcss_ok(j, j->gb ? j->desc->read(j->ctx, j->gb, j->block->payload, &state, nut)
                            : j->desc->write(j->ctx, j->pb, j->block->payload, &state, nut));
}
bool ff_lcss_tail(uint64_t h, uint64_t left, uint64_t *last)
{
    GetBitContext tail = *lcss_job(h)->gb;
    if (left > 8)
        skip_bits_long(&tail, left - 8);
    *last = get_bits(&tail, FFMIN(left, 8));
    return true;
}
bool ff_lcss_set_extension(uint64_t h, uint64_t len)
{ lcss_job(h)->block->extension_bit_length = len; return true; }
bool ff_lcss_set_size(uint64_t h, uint64_t len)
{ lcss_job(h)->block->payload_size = len; return true; }
bool ff_lcss_custom_size(uint64_t h, uint64_t init, uint64_t *out)
{
    LCSSJob *j = lcss_job(h);
    uint32_t size = init;
    if (!lcss_ok(j, lcss_multi(j, "custom_byte_size", &size))) return false;
    *out = size;
    return true;
}
bool ff_lcss_remaining_bytes(uint64_t h, uint64_t *left)
{ *left = (uint32_t)(get_bits_left(lcss_job(h)->gb) / 8); return true; }
bool ff_lcss_invalid(uint64_t h, uint64_t kind, uint64_t value)
{
    LCSSJob *j = lcss_job(h);
    if (kind == 0)
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Invalid NAL unit type %d.\n", (int)value);
    else if (kind == 1)
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "payload_size_type == 6\n");
    else
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Invalid process block: payload_size too large (%"PRIu32" bytes).\n",
               (uint32_t)value);
    return false;
}
bool ff_lcss_begin_block(uint64_t h, uint64_t index, uint64_t type, uint64_t bytes)
{
    LCSSJob *j = lcss_job(h);
    LCEVCRawProcessBlockList *list = &((LCEVCRawNAL *)j->current)->process_block_list;
    int start = get_bits_count(j->gb);
    if (!lcss_ok(j, init_get_bits(&j->payload, j->gb->buffer, start + (uint32_t)bytes * 8)))
        return false;
    skip_bits_long(&j->payload, start);
    if (!lcss_ok(j, ff_cbs_lcevc_list_add(list, -1))) return false;
    j->block = &list->blocks[index];
    j->block->payload_type = type;
    j->block->payload_size = bytes;
    j->outer = j->gb;
    j->gb = &j->payload;
    return true;
}
bool ff_lcss_finish_block(uint64_t h, uint64_t bytes)
{
    LCSSJob *j = lcss_job(h);
    j->gb = j->outer;
    skip_bits_long(j->gb, 8 * bytes);
    return true;
}
bool ff_lcss_count(uint64_t h, uint64_t *count)
{ *count = ((LCEVCRawNAL *)lcss_job(h)->current)->process_block_list.nb_blocks; return true; }
bool ff_lcss_save_writer(uint64_t h, uint64_t index)
{
    LCSSJob *j = lcss_job(h);
    j->block = &((LCEVCRawNAL *)j->current)->process_block_list.blocks[index];
    j->trace = j->ctx->trace_enable;
    j->ctx->trace_enable = 0;
    j->checkpoint = *j->pb;
    return true;
}
bool ff_lcss_reset_writer(uint64_t h)
{ LCSSJob *j = lcss_job(h); *j->pb = j->checkpoint; return true; }
bool ff_lcss_restore_trace(uint64_t h)
{ LCSSJob *j = lcss_job(h); j->ctx->trace_enable = j->trace; return true; }
