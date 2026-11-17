/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef CBS_SEI_SYNTAX_ADAPTER_H
#define CBS_SEI_SYNTAX_ADAPTER_H
#include <vive_cbs_sei_syntax.h>

typedef struct CSEIJob {
    CodedBitstreamContext *ctx;
    void *record;
    SEIRawMessage *message;
    SEIRawMessageList *list;
    const SEIMessageTypeDescriptor *desc;
    GetBitContext *gb, *outer, payload;
    PutBitContext *pb, checkpoint;
    int trace, error;
} CSEIJob;
static CSEIJob *csei_job(uint64_t handle) { return (CSEIJob *)(uintptr_t)handle; }
static bool csei_status(CSEIJob *j, int result)
{
    if (result >= 0) return true;
    j->error = result;
    return false;
}

typedef struct CSEIMember {
    const char *name;
    size_t offset, size, rank, stride[3];
} CSEIMember;

#define CSEI_ELEM(t, m) sizeof(((t *)0)->m)
#define SEI_FIELD0(i,t,m,n) [i] = { n, offsetof(t,m), CSEI_ELEM(t,m), 0 },
#define SEI_FIELD1(i,t,m,n) [i] = { n, offsetof(t,m), CSEI_ELEM(t,m[0]), 1, {CSEI_ELEM(t,m[0])} },
#define SEI_FIELD2(i,t,m,n) [i] = { n, offsetof(t,m), CSEI_ELEM(t,m[0][0]), 2, {CSEI_ELEM(t,m[0]), CSEI_ELEM(t,m[0][0])} },
#define SEI_FIELD3(i,t,m,n) [i] = { n, offsetof(t,m), CSEI_ELEM(t,m[0][0][0]), 3, {CSEI_ELEM(t,m[0]), CSEI_ELEM(t,m[0][0]), CSEI_ELEM(t,m[0][0][0])} },
static const CSEIMember csei_members[] = {
#include <cbs_sei_syntax_members.inc>
};
#undef CSEI_ELEM
#undef SEI_FIELD0
#undef SEI_FIELD1
#undef SEI_FIELD2
#undef SEI_FIELD3

static uint32_t csei_load(const void *p, size_t size)
{
    if (size == 1) return *(const uint8_t *)p;
    if (size == 2) return *(const uint16_t *)p;
    return *(const uint32_t *)p;
}
static void csei_store(void *p, size_t size, uint32_t value)
{
    if (size == 1) *(uint8_t *)p = value;
    else if (size == 2) *(uint16_t *)p = value;
    else *(uint32_t *)p = value;
}
bool ff_csei_load(uint64_t h, uint64_t id, uint64_t *out)
{
    const CSEIMember *m = &csei_members[id];
    *out = csei_load((uint8_t *)csei_job(h)->record + m->offset, m->size);
    return true;
}

static int csei_unsigned(CSEIJob *j, const char *name, const int *subs, uint32_t *value,
                         int width, uint32_t min, uint32_t max)
{
    return j->gb ? ff_cbs_read_unsigned(j->ctx, j->gb, width, name, subs, value, min, max)
                 : ff_cbs_write_unsigned(j->ctx, j->pb, width, name, subs, *value, min, max);
}

bool ff_csei_member(uint64_t h, uint64_t id, uint64_t coding, uint64_t width,
                    uint64_t lo, uint64_t hi, uint64_t a, uint64_t b, uint64_t c, uint64_t *out)
{
    CSEIJob *j = csei_job(h);
    const CSEIMember *m = &csei_members[id];
    uint8_t *p = (uint8_t *)j->record + m->offset + a*m->stride[0] + b*m->stride[1] + c*m->stride[2];
    int indices[] = { m->rank, a, b, c };
    const int *subs = m->rank ? indices : NULL;
    uint32_t v = j->gb ? 0 : csei_load(p, m->size);
    int err;
    switch (coding) {
    case 0:
        err = j->gb ? ff_cbs_read_simple_unsigned(j->ctx, j->gb, width, m->name, &v)
                    : ff_cbs_write_simple_unsigned(j->ctx, j->pb, width, m->name, v);
        break;
    case 1:
        err = csei_unsigned(j, m->name, subs, &v, width, lo, hi);
        break;
    case 2:
        err = j->gb ? ff_cbs_read_ue_golomb(j->ctx, j->gb, m->name, subs, &v, lo, hi)
                    : ff_cbs_write_ue_golomb(j->ctx, j->pb, m->name, subs, v, lo, hi);
        break;
    default: {
        /* The signed syntax field is stored as int16_t in the native payload. */
        int32_t sv = (int16_t)v;
        err = j->gb ? ff_cbs_read_se_golomb(j->ctx, j->gb, m->name, subs, &sv, (int32_t)lo, (int32_t)hi)
                    : ff_cbs_write_se_golomb(j->ctx, j->pb, m->name, subs, sv, (int32_t)lo, (int32_t)hi);
        v = sv;
        break;
    }
    }
    if (!csei_status(j, err)) return false;
    if (j->gb) csei_store(p, m->size, v);
    *out = csei_load(p, m->size);
    return true;
}

bool ff_csei_header(uint64_t h, uint64_t id)
{
    static const char *const names[] = { "Filler Payload", "User Data Registered ITU-T T.35",
        "User Data Unregistered", "Frame Packing Arrangement", "Decoded Picture Hash",
        "Mastering Display Colour Volume", "Content Light Level Information",
        "Alternative Transfer Characteristics", "Ambient Viewing Environment",
        "Film Grain Characteristics", "Display Orientation", "Frame-field information" };
    ff_cbs_trace_header(csei_job(h)->ctx, names[id]);
    return true;
}
bool ff_csei_token(uint64_t h, uint64_t id, uint64_t w, uint64_t lo, uint64_t hi,
                   uint64_t input, uint64_t *out)
{
    static const char *const names[] = { "ff_byte", "fp_arrangement_reserved_byte", "bit_equal_to_one",
        "bit_equal_to_zero", "last_payload_type_byte", "last_payload_size_byte" };
    CSEIJob *j = csei_job(h);
    uint32_t v = input;
    if (!csei_status(j, csei_unsigned(j, names[id], NULL, &v, w, lo, hi))) return false;
    *out = v;
    return true;
}
bool ff_csei_filler_size(uint64_t h, uint64_t writing, uint64_t size, uint64_t *len)
{
    SEIRawFillerPayload *r = csei_job(h)->record;
    if (!writing) r->payload_size = size;
    *len = r->payload_size;
    return true;
}
bool ff_csei_bad_user(uint64_t h, uint64_t registered)
{
    av_log(csei_job(h)->ctx->log_ctx, AV_LOG_ERROR, "Invalid SEI user data %s payload.\n",
           registered ? "registered" : "unregistered");
    return false;
}

typedef struct CSEIUser {
    uint8_t **data, **ref, *prefix;
    size_t *length;
} CSEIUser;
static CSEIUser csei_user(CSEIJob *j, bool registered)
{
    if (registered) {
        SEIRawUserDataRegistered *r = j->record;
        return (CSEIUser){ &r->data, &r->data_ref, &r->itu_t_t35_country_code, &r->data_length };
    }
    SEIRawUserDataUnregistered *r = j->record;
    return (CSEIUser){ &r->data, &r->data_ref, r->uuid_iso_iec_11578, &r->data_length };
}
bool ff_csei_user_length(uint64_t h, uint64_t registered, uint64_t writing,
                         uint64_t supplied, uint64_t *size)
{
    CSEIUser r = csei_user(csei_job(h), registered);
    if (!writing) *r.length = supplied;
    *size = *r.length;
    return true;
}
bool ff_csei_user_region(uint64_t h, uint64_t registered, uint64_t writing,
                         uint64_t size, uint64_t prefix)
{
    CSEIJob *j = csei_job(h);
    CSEIUser r = csei_user(j, registered);
    if (!writing) {
        *r.ref = av_refstruct_allocz((uint32_t)size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!*r.ref) return csei_status(j, AVERROR(ENOMEM));
        if (registered) {
            const SEIRawUserDataRegistered *cur = j->record;
            (*r.ref)[0] = cur->itu_t_t35_country_code;
            if (prefix == 2) (*r.ref)[1] = cur->itu_t_t35_country_code_extension_byte;
        } else {
            memcpy(*r.ref, r.prefix, prefix);
        }
        *r.data = *r.ref + prefix;
    } else if (!*r.data) {
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "current->data must be set for writing.\n");
        return false;
    }
    return true;
}
bool ff_csei_user_byte(uint64_t h, uint64_t registered, uint64_t i, uint64_t subscript)
{
    CSEIJob *j = csei_job(h);
    uint8_t *p = *csei_user(j, registered).data + i;
    int subs[] = { 1, subscript };
    uint32_t v = j->gb ? 0 : *p;
    const char *name = registered ? "itu_t_t35_payload_byte[]" : "user_data_payload_byte[i]";
    if (!csei_status(j, csei_unsigned(j, name, subs, &v, 8, 0, 255))) return false;
    if (j->gb) *p = v;
    return true;
}

bool ff_csei_message(uint64_t h, uint64_t *type, uint64_t *size, uint64_t *ext)
{
    SEIRawMessage *m = csei_job(h)->message;
    *type = m->payload_type; *size = m->payload_size; *ext = m->extension_bit_length;
    return true;
}
bool ff_csei_descriptor(uint64_t h, uint64_t type, uint64_t *known)
{
    CSEIJob *j = csei_job(h);
    j->desc = ff_cbs_sei_find_type(j->ctx, type);
    *known = !!j->desc;
    return true;
}
bool ff_csei_new_payload(uint64_t h)
{
    CSEIJob *j = csei_job(h);
    return csei_status(j, ff_cbs_sei_alloc_message_payload(j->message, j->desc));
}
bool ff_csei_run(uint64_t h, uint64_t type, uint64_t size, uint64_t ext, uint64_t *flag)
{
    CSEIJob *j = csei_job(h);
    SEIMessageState state = { .payload_type = type, .payload_size = size, .extension_present = !!ext };
    int err = j->gb ? j->desc->read(j->ctx, j->gb, j->message->payload, &state)
                    : j->desc->write(j->ctx, j->pb, j->message->payload, &state);
    if (!csei_status(j, err)) return false;
    *flag = state.extension_present; /* Codec-specific syntax may update this during writing. */
    return true;
}
bool ff_csei_position(uint64_t h, uint64_t *pos)
{
    CSEIJob *j = csei_job(h);
    *pos = j->gb ? get_bits_count(j->gb) : put_bits_count(j->pb);
    return true;
}
bool ff_csei_tail(uint64_t h, uint64_t left, uint64_t *length)
{
    GetBitContext tail = *csei_job(h)->gb;
    if (left > 8) skip_bits_long(&tail, left - 8);
    return vive_csei_extension_length(left, get_bits(&tail, FFMIN(left, 8)), length);
}
bool ff_csei_set_extension(uint64_t h, uint64_t len)
{ csei_job(h)->message->extension_bit_length = len; return true; }
bool ff_csei_set_size(uint64_t h, uint64_t size)
{ csei_job(h)->message->payload_size = size; return true; }
bool ff_csei_raw_area(uint64_t h, uint64_t ext, uint64_t n)
{
    CSEIJob *j = csei_job(h);
    SEIRawMessage *m = j->message;
    if (j->gb) {
        if (ext) {
            m->extension_data = av_refstruct_allocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
            if (!m->extension_data) return csei_status(j, AVERROR(ENOMEM));
        } else {
            m->payload_ref = av_refstruct_allocz((uint32_t)n + AV_INPUT_BUFFER_PADDING_SIZE);
            if (!m->payload_ref) return csei_status(j, AVERROR(ENOMEM));
            m->payload = m->payload_ref;
        }
    } else if (ext ? !m->extension_data : !m->payload) {
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "%s must be set for writing.\n",
               ext ? "current->extension_data" : "current->payload");
        return false;
    }
    return true;
}
bool ff_csei_raw_field(uint64_t h, uint64_t ext, uint64_t i, uint64_t w)
{
    CSEIJob *j = csei_job(h);
    uint8_t *p = ext ? j->message->extension_data : j->message->payload;
    uint32_t v = j->gb ? 0 : p[i];
    int subs[] = { 1, i };
    if (!csei_status(j, csei_unsigned(j, ext ? "reserved_payload_extension_data" : "payload_byte[i]",
                                      ext ? NULL : subs, &v, w, 0, MAX_UINT_BITS(w)))) return false;
    if (j->gb) p[i] = v;
    return true;
}
bool ff_csei_peek(uint64_t h, uint64_t *v) { *v = show_bits(csei_job(h)->gb, 8); return true; }
bool ff_csei_remaining(uint64_t h, uint64_t *n) { *n = (uint32_t)(get_bits_left(csei_job(h)->gb) / 8); return true; }
bool ff_csei_bad_size(uint64_t h, uint64_t n)
{
    av_log(csei_job(h)->ctx->log_ctx, AV_LOG_ERROR, "Invalid SEI message: payload_size too large (%"PRIu32" bytes).\n", (uint32_t)n);
    return false;
}
bool ff_csei_begin(uint64_t h, uint64_t k, uint64_t type, uint64_t size)
{
    CSEIJob *j = csei_job(h);
    int start = get_bits_count(j->gb);
    if (!csei_status(j, init_get_bits(&j->payload, j->gb->buffer, start + 8 * (uint32_t)size)))
        return false;
    skip_bits_long(&j->payload, start);
    if (!csei_status(j, ff_cbs_sei_list_add(j->list))) return false;
    j->message = &j->list->messages[k];
    j->message->payload_type = type;
    j->message->payload_size = size;
    j->outer = j->gb;
    j->gb = &j->payload;
    return true;
}
bool ff_csei_end(uint64_t h, uint64_t size)
{
    CSEIJob *j = csei_job(h);
    j->gb = j->outer;
    skip_bits_long(j->gb, 8*size);
    return true;
}
bool ff_csei_more(uint64_t h, uint64_t *yes)
{ *yes = ff_cbs_h2645_read_more_rbsp_data(csei_job(h)->gb); return true; }
bool ff_csei_count(uint64_t h, uint64_t *n) { *n = csei_job(h)->list->nb_messages; return true; }
bool ff_csei_save(uint64_t h, uint64_t index)
{
    CSEIJob *j = csei_job(h);
    j->message = &j->list->messages[index];
    j->trace = j->ctx->trace_enable;
    j->ctx->trace_enable = 0;
    j->checkpoint = *j->pb;
    return true;
}
bool ff_csei_reset(uint64_t h) { CSEIJob *j = csei_job(h); *j->pb = j->checkpoint; return true; }
bool ff_csei_restore(uint64_t h) { CSEIJob *j = csei_job(h); j->ctx->trace_enable = j->trace; return true; }
#endif
