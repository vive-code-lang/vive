/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_cbs_sei_messages.h>

typedef struct FFViveSEIMessages {
    CodedBitstreamContext *ctx;
    CodedBitstreamFragment *au;
    const SEIMessageTypeDescriptor *specific, *desc;
    unsigned family;
    SEIRawMessageList *list;
    SEIRawMessage **iter;
    void *payload, *ref;
    uint32_t type;
} FFViveSEIMessages;

static FFViveSEIMessages *seim(uint64_t h)
{
    return (FFViveSEIMessages *)(uintptr_t)h;
}

static FFViveSEIMessages seim_context(CodedBitstreamContext *ctx)
{
    FFViveSEIMessages j = { .ctx = ctx };
    switch (ctx->codec->codec_id) {
    case AV_CODEC_ID_H264:
        j.family = 1;
#if CBS_H264
        j.specific = ff_cbs_sei_h264_types;
#endif
        break;
    case AV_CODEC_ID_HEVC:
        j.family = 2;
#if CBS_H265
        j.specific = ff_cbs_sei_h265_types;
#endif
        break;
    case AV_CODEC_ID_VVC:
        j.family = 3;
        j.specific = cbs_sei_h274_types;
        break;
    default:
        break;
    }
    return j;
}

bool ff_vive_seim_descriptor(uint64_t h, uint64_t table, uint64_t i, uint64_t *present, uint64_t *type)
{
    FFViveSEIMessages *j = seim(h);
    const SEIMessageTypeDescriptor *entries = table ? cbs_sei_common_types : j->specific;
    *present = entries && entries[i].type >= 0;
    j->desc = *present ? &entries[i] : NULL;
    *type = *present ? j->desc->type : 0;
    return true;
}

const SEIMessageTypeDescriptor *ff_cbs_sei_find_type(CodedBitstreamContext *ctx, int type)
{
    FFViveSEIMessages j = seim_context(ctx);
    uint64_t found;
    return vive_seim_lookup((uintptr_t)&j, (uint32_t)type, &found) && found ? j.desc : NULL;
}

static void seim_free_registered(AVRefStructOpaque unused, void *obj)
{
    av_refstruct_unref(&((SEIRawUserDataRegistered *)obj)->data_ref);
}

static void seim_free_unregistered(AVRefStructOpaque unused, void *obj)
{
    av_refstruct_unref(&((SEIRawUserDataUnregistered *)obj)->data_ref);
}

int ff_cbs_sei_alloc_message_payload(SEIRawMessage *msg, const SEIMessageTypeDescriptor *desc)
{
    static void (*const release[])(AVRefStructOpaque, void *) = { NULL, seim_free_registered, seim_free_unregistered };
    uint64_t id;
    av_assert0(!msg->payload && !msg->payload_ref);
    msg->payload_type = desc->type;
    vive_seim_payload_finalizer(msg->payload_type, &id);
    msg->payload_ref = av_refstruct_alloc_ext(desc->size, 0, NULL, release[id]);
    if (!msg->payload_ref)
        return AVERROR(ENOMEM);
    msg->payload = msg->payload_ref;
    return 0;
}

bool ff_vive_seim_reserve(uint64_t h, uint64_t capacity)
{
    SEIRawMessageList *list = seim(h)->list;
    void *p = av_realloc_array(list->messages, capacity, sizeof(*list->messages));
    if (!p)
        return false;
    list->messages = p;
    list->nb_messages_allocated = capacity;
    return true;
}

bool ff_vive_seim_clear_rows(uint64_t h, uint64_t start, uint64_t count)
{
    SEIRawMessage *rows = seim(h)->list->messages;
    memset(rows + start, 0, count * sizeof(*rows));
    return true;
}

bool ff_vive_seim_set_count(uint64_t h, uint64_t n)
{
    seim(h)->list->nb_messages = n;
    return true;
}

int ff_cbs_sei_list_add(SEIRawMessageList *list)
{
    FFViveSEIMessages j = { .list = list };
    uint64_t result;
    av_assert0(list->nb_messages <= list->nb_messages_allocated);
    if (!vive_seim_append_row((uintptr_t)&j, list->nb_messages, list->nb_messages_allocated, AVERROR(ENOMEM), &result))
        return AVERROR_BUG;
    return (int)(int64_t)result;
}

bool ff_vive_seim_payload_unref(uint64_t h, uint64_t i)
{
    av_refstruct_unref(&seim(h)->list->messages[i].payload_ref);
    return true;
}

bool ff_vive_seim_extension_unref(uint64_t h, uint64_t i)
{
    av_refstruct_unref(&seim(h)->list->messages[i].extension_data);
    return true;
}

bool ff_vive_seim_free_rows(uint64_t h)
{
    av_free(seim(h)->list->messages);
    return true;
}

void ff_cbs_sei_free_message_list(SEIRawMessageList *list)
{
    FFViveSEIMessages j = { .list = list };
    vive_seim_release_list((uintptr_t)&j, list->nb_messages);
}

bool ff_vive_seim_unit(uint64_t h, uint64_t i, uint64_t *kind, uint64_t *live)
{
    CodedBitstreamUnit *u = &seim(h)->au->units[i];
    *kind = u->type;
    *live = u->content != NULL;
    return true;
}

bool ff_vive_seim_list(uint64_t h, uint64_t i, uint64_t *count)
{
    static const size_t offset[] = { 0, offsetof(H264RawSEI, message_list),
        offsetof(H265RawSEI, message_list), offsetof(H266RawSEI, message_list) };
    FFViveSEIMessages *j = seim(h);
    uint8_t *data = j->au->units[i].content;
    j->list = (SEIRawMessageList *)(data + offset[j->family]);
    *count = j->list->nb_messages;
    return true;
}

bool ff_vive_seim_insert(uint64_t h, uint64_t i, uint64_t kind, uint64_t *status)
{
    *status = ff_cbs_insert_unit_content(seim(h)->au, i, kind, NULL, NULL);
    return true;
}

bool ff_vive_seim_allocate(uint64_t h, uint64_t i, uint64_t *status)
{
    FFViveSEIMessages *j = seim(h);
    *status = ff_cbs_alloc_unit_content(j->ctx, &j->au->units[i]);
    return true;
}

bool ff_vive_seim_remove(uint64_t h, uint64_t i)
{
    ff_cbs_delete_unit(seim(h)->au, i);
    return true;
}

bool ff_vive_seim_header(uint64_t h, uint64_t i, uint64_t kind)
{
    FFViveSEIMessages *j = seim(h);
    void *p = j->au->units[i].content;
    switch (j->family) {
    case 1: ((H264RawSEI *)p)->nal_unit_header.nal_unit_type = kind; break;
    case 2:
        ((H265RawSEI *)p)->nal_unit_header.nal_unit_type = kind;
        ((H265RawSEI *)p)->nal_unit_header.nuh_temporal_id_plus1 = 1;
        break;
    case 3:
        ((H266RawSEI *)p)->nal_unit_header.nal_unit_type = kind;
        ((H266RawSEI *)p)->nal_unit_header.nuh_temporal_id_plus1 = 1;
        break;
    }
    return true;
}

bool ff_vive_seim_append(uint64_t h, uint64_t *status)
{
    *status = ff_cbs_sei_list_add(seim(h)->list);
    return true;
}

bool ff_vive_seim_retain(uint64_t h)
{
    FFViveSEIMessages *j = seim(h);
    j->ref = av_refstruct_ref(j->ref);
    return true;
}

bool ff_vive_seim_publish(uint64_t h, uint64_t i)
{
    FFViveSEIMessages *j = seim(h);
    SEIRawMessage *m = &j->list->messages[i];
    m->payload_type = j->type;
    m->payload = j->payload;
    m->payload_ref = j->ref;
    return true;
}

int ff_cbs_sei_add_message(CodedBitstreamContext *ctx, CodedBitstreamFragment *au, int prefix,
                           uint32_t type, void *payload, void *ref)
{
    FFViveSEIMessages j = seim_context(ctx);
    uint64_t status;
    j.au = au;
    j.type = type;
    j.payload = payload;
    j.ref = ref;
    if (!vive_seim_add((uintptr_t)&j, j.family, au->nb_units, !!prefix, type, !!ref, AVERROR(EINVAL), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

bool ff_vive_seim_message(uint64_t h, uint64_t i, uint64_t *kind, uint64_t *current)
{
    FFViveSEIMessages *j = seim(h);
    SEIRawMessage *m = &j->list->messages[i];
    *kind = m->payload_type;
    *current = j->iter && m == *j->iter;
    return true;
}

bool ff_vive_seim_yield(uint64_t h, uint64_t i)
{
    FFViveSEIMessages *j = seim(h);
    *j->iter = &j->list->messages[i];
    return true;
}

int ff_cbs_sei_find_message(CodedBitstreamContext *ctx, CodedBitstreamFragment *au,
                            uint32_t type, SEIRawMessage **iter)
{
    FFViveSEIMessages j = seim_context(ctx);
    uint64_t status;
    j.au = au;
    j.iter = iter;
    if (!vive_seim_find((uintptr_t)&j, j.family, au->nb_units, type, !*iter, AVERROR(ENOENT), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

bool ff_vive_seim_compact(uint64_t h, uint64_t i, uint64_t n)
{
    SEIRawMessage *row = &seim(h)->list->messages[i];
    memmove(row, row + 1, n * sizeof(*row));
    return true;
}

void ff_cbs_sei_delete_message_type(CodedBitstreamContext *ctx, CodedBitstreamFragment *au, uint32_t type)
{
    FFViveSEIMessages j = seim_context(ctx);
    j.au = au;
    vive_seim_delete((uintptr_t)&j, j.family, au->nb_units, type);
}
