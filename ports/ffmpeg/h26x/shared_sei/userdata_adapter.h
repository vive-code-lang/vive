/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "userdata_abi.h"

static FFViveSEIMessage *ff_vive_ud_message(uint64_t job)
{
    return (FFViveSEIMessage *)(uintptr_t)job;
}

bool ff_vive_ud_advance(uint64_t job, uint64_t amount)
{
    bytestream2_skipu(ff_vive_ud_message(job)->bytes, amount);
    return true;
}

bool ff_vive_ud_errors(uint64_t *invalid, uint64_t *nomem)
{
    *invalid = (int64_t)AVERROR_INVALIDDATA;
    *nomem = (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_ud_hevc_support(uint64_t *enabled)
{
    *enabled = CONFIG_HEVC_SEI;
    return true;
}

bool ff_vive_ud_unsupported(uint64_t job, uint64_t country, uint64_t provider)
{
    av_log(ff_vive_ud_message(job)->logctx, AV_LOG_VERBOSE,
           "Unsupported User Data Registered ITU-T T35 SEI message (country_code = %d, provider_code = %d)\n",
           (int)country, (int)provider);
    return true;
}

bool ff_vive_ud_unknown_atsc(uint64_t job, uint64_t identifier)
{
    av_log(ff_vive_ud_message(job)->logctx, AV_LOG_VERBOSE,
           "Unsupported User Data Registered ITU-T T35 SEI message (atsc user_identifier = 0x%04x)\n",
           (unsigned)identifier);
    return true;
}

bool ff_vive_ud_set_afd(uint64_t job, uint64_t value)
{
    H2645SEIAFD *afd = &ff_vive_ud_message(job)->sei->afd;
    afd->active_format_description = value;
    afd->present = 1;
    return true;
}

bool ff_vive_ud_aux_payload(uint64_t job, uint64_t grain, uint64_t *status)
{
    FFViveSEIMessage *m = ff_vive_ud_message(job);
    const uint8_t *data = m->bytes->buffer;
    int size = bytestream2_get_bytes_left(m->bytes);
#if CONFIG_HEVC_SEI
    if (grain) {
        *status = (int64_t)ff_aom_parse_film_grain_sets(&m->sei->aom_film_grain, data, size);
        return true;
    }
#endif
    *status = (int64_t)ff_parse_a53_cc(&m->sei->a53_caption.buf_ref, data, size);
    return true;
}

static AVBufferRef **ff_vive_ud_buffer(H2645SEI *sei, uint64_t family)
{
    switch (family) {
    case 0: return &sei->lcevc.info;
    case 1: return &sei->dynamic_hdr_plus.info;
    default: return &sei->dynamic_hdr_vivid.info;
    }
}

bool ff_vive_ud_unref(uint64_t job, uint64_t family)
{
    av_buffer_unref(ff_vive_ud_buffer(ff_vive_ud_message(job)->sei, family));
    return true;
}

bool ff_vive_ud_alloc(uint64_t size, uint64_t *ref)
{
    *ref = (uintptr_t)av_buffer_alloc(size);
    return true;
}

bool ff_vive_ud_copy(uint64_t job, uint64_t ref, uint64_t size)
{
    AVBufferRef *buf = (AVBufferRef *)(uintptr_t)ref;
    bytestream2_get_bufferu(ff_vive_ud_message(job)->bytes, buf->data, size);
    return true;
}

bool ff_vive_ud_set_lcevc(uint64_t job, uint64_t ref)
{
    ff_vive_ud_message(job)->sei->lcevc.info = (AVBufferRef *)(uintptr_t)ref;
    return true;
}

bool ff_vive_ud_hdr_alloc(uint64_t family, uint64_t *ptr, uint64_t *size)
{
#if CONFIG_HEVC_SEI
    size_t length;
    *ptr = family == 1 ? (uintptr_t)av_dynamic_hdr_plus_alloc(&length) :
                         (uintptr_t)av_dynamic_hdr_vivid_alloc(&length);
    *size = *ptr ? length : 0;
    return true;
#else
    return false;
#endif
}

bool ff_vive_ud_hdr_parse(uint64_t job, uint64_t family, uint64_t ptr, uint64_t *status)
{
#if CONFIG_HEVC_SEI
    GetByteContext *bytes = ff_vive_ud_message(job)->bytes;
    int size = bytestream2_get_bytes_left(bytes);
    void *metadata = (void *)(uintptr_t)ptr;
    *status = (int64_t)(family == 1 ?
        av_dynamic_hdr_plus_from_t35(metadata, bytes->buffer, size) :
        ff_parse_itu_t_t35_to_dynamic_hdr_vivid(metadata, bytes->buffer, size));
    return true;
#else
    return false;
#endif
}

bool ff_vive_ud_hdr_install(uint64_t job, uint64_t family, uint64_t ptr, uint64_t size, uint64_t *ref)
{
    AVBufferRef **dest = ff_vive_ud_buffer(ff_vive_ud_message(job)->sei, family);
    *dest = av_buffer_create((uint8_t *)(uintptr_t)ptr, size, NULL, NULL, 0);
    *ref = (uintptr_t)*dest;
    return true;
}

bool ff_vive_ud_free(uint64_t ptr)
{
    av_free((void *)(uintptr_t)ptr);
    return true;
}

bool ff_vive_ud_reserve(uint64_t job, uint64_t *ok)
{
    H2645SEIUnregistered *u = &ff_vive_ud_message(job)->sei->unregistered;
    AVBufferRef **list = av_realloc_array(u->buf_ref, u->nb_buf_ref + 1, sizeof(*list));
    *ok = !!list;
    if (list)
        u->buf_ref = list;
    return true;
}

bool ff_vive_ud_append(uint64_t job, uint64_t ref, uint64_t size)
{
    H2645SEIUnregistered *u = &ff_vive_ud_message(job)->sei->unregistered;
    AVBufferRef *buf = (AVBufferRef *)(uintptr_t)ref;
    buf->data[size] = 0;
    buf->size = size;
    u->buf_ref[u->nb_buf_ref++] = buf;
    return true;
}

bool ff_vive_ud_build(uint64_t job, uint64_t value)
{
    ff_vive_ud_message(job)->sei->unregistered.x264_build = value;
    return true;
}
