/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_hdrplus.h"

#define HP_REF_HEADER(s, w, field) ((s)->field)
#define HP_REF_WINDOW(s, w, field) ((s)->params[w].field)
#define HP_GET_INTEGER(field) do { *n = (int64_t)(field); *d = 1; } while (0)
#define HP_GET_RATIONAL(field) do { *n = (int64_t)(field).num; *d = (int64_t)(field).den; } while (0)
#define HP_SET_INTEGER(field) ((field) = n)
#define HP_SET_RATIONAL(field) ((field) = av_make_q((int)n, (int)d))

#define HP_ACCESSORS(name, owner, type, member) \
bool ff_vive_hp_get_##name(uint64_t job, uint64_t w, uint64_t i, uint64_t j, uint64_t *n, uint64_t *d) \
{ \
    const AVDynamicHDRPlus *s = (const AVDynamicHDRPlus *)(uintptr_t)job; \
    HP_GET_##type(HP_REF_##owner(s, w, member)); \
    return true; \
} \
bool ff_vive_hp_set_##name(uint64_t job, uint64_t w, uint64_t i, uint64_t j, uint64_t n, uint64_t d) \
{ \
    AVDynamicHDRPlus *s = (AVDynamicHDRPlus *)(uintptr_t)job; \
    HP_SET_##type(HP_REF_##owner(s, w, member)); \
    return true; \
}
HDRPLUS_FIELDS(HP_ACCESSORS)
#undef HP_ACCESSORS
#undef HP_SET_RATIONAL
#undef HP_SET_INTEGER
#undef HP_GET_RATIONAL
#undef HP_GET_INTEGER
#undef HP_REF_WINDOW
#undef HP_REF_HEADER

int av_dynamic_hdr_plus_from_t35(AVDynamicHDRPlus *s, const uint8_t *data, size_t size)
{
    if (!s)
        return AVERROR(ENOMEM);
    if (size > AV_HDR_PLUS_MAX_PAYLOAD_SIZE)
        return AVERROR(EINVAL);
    return vive_hdrplus_transfer(data, size, NULL, 0, (uintptr_t)s, 1) ? 0 : AVERROR_INVALIDDATA;
}

int av_dynamic_hdr_plus_to_t35(const AVDynamicHDRPlus *s, uint8_t **data, size_t *size)
{
    uint64_t needed;
    uint8_t *buf;
    if (!s || ((!data || *data) && !size))
        return AVERROR(EINVAL);
    if (!vive_hdrplus_size((uintptr_t)s, &needed) || needed > AV_HDR_PLUS_MAX_PAYLOAD_SIZE)
        return AVERROR(EINVAL);
    if (!data) {
        *size = needed;
        return 0;
    }
    buf = *data;
    if (buf) {
        if (*size < needed)
            return AVERROR_BUFFER_TOO_SMALL;
    } else {
        /* Some legal inputs reserve bits that the 8.1.1 writer omits. */
        buf = av_mallocz(needed);
        if (!buf)
            return AVERROR(ENOMEM);
    }
    if (!vive_hdrplus_transfer(NULL, 0, buf, needed, (uintptr_t)s, 0)) {
        if (!*data)
            av_free(buf);
        return AVERROR(EINVAL);
    }
    *data = buf;
    if (size)
        *size = needed;
    return 0;
}
