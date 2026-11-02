/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_FITS_CARD
#include VIVE_FITS_CARD_BODY
#include "libavutil/intfloat.h"

typedef struct {
    FITSHeader *header;
    void *log;
    AVDictionary ***metadata;
    const char *key, *value;
} FITSCard;

static inline bool ff_fits_field(uint64_t job, uint64_t field, uint64_t v)
{
    FITSHeader *h = ((FITSCard *)(uintptr_t)job)->header;
    switch (field) {
    case  2: h->image_extension = v; break;
    case  3: h->bitpix = (int64_t)v; break;
    case  4: h->naxis = v; break;
    case  6: h->blank = (int64_t)v; break;
    case  7: h->bscale = av_int2double(v); break;
    case  8: h->bzero = av_int2double(v); break;
    case  9: h->rgb = v; break;
    case 10: h->data_max = av_int2double(v); break;
    case 11: h->data_min = av_int2double(v); break;
    case 13: h->groups = v; break;
    case 14: h->gcount = v; break;
    case 15: h->pcount = v; break;
    case 16: h->state = v; break;
    case 17: h->naxis_index = v; break;
    case 18: h->blank_found = v; break;
    case 19: h->data_max_found = v; break;
    case 20: h->data_min_found = v; break;
    default: return false;
    }
    return true;
}

static inline bool ff_fits_axis(uint64_t job, uint64_t index, uint64_t value)
{
    ((FITSCard *)(uintptr_t)job)->header->naxisn[index] = value;
    return true;
}

static inline bool ff_fits_clear_axes(uint64_t job)
{
    FITSHeader *h = ((FITSCard *)(uintptr_t)job)->header;
    memset(h->naxisn, 0, sizeof(h->naxisn));
    return true;
}

static inline bool ff_fits_decimal(uint64_t job, uint64_t *bits)
{
    double v;
    if (sscanf(((FITSCard *)(uintptr_t)job)->value, "%lf", &v) != 1)
        return false;
    *bits = av_double2int(v);
    return true;
}

static inline bool ff_fits_le_f64(uint64_t a, uint64_t b, uint64_t *result)
{
    *result = av_int2double(a) <= av_int2double(b);
    return true;
}

static inline bool ff_fits_warn_simple(uint64_t job)
{
    av_log(((FITSCard *)(uintptr_t)job)->log, AV_LOG_WARNING, "not a standard FITS file\n");
    return true;
}

static inline bool ff_fits_metadata(uint64_t job, uint64_t *code)
{
    FITSCard *s = (FITSCard *)(uintptr_t)job;
    *code = (int64_t)av_dict_set(*s->metadata, s->key, s->value, 0);
    return true;
}

int avpriv_fits_header_init(FITSHeader *header, FITSHeaderState state)
{
    FITSCard s = { .header = header };
    return vive_fits_header_defaults((uintptr_t)&s, state) ? 0 : AVERROR_INVALIDDATA;
}

int avpriv_fits_header_parse_line(void *log, FITSHeader *h, const uint8_t line[80], AVDictionary ***metadata)
{
    uint8_t key[9], value[72];
    uint64_t tag, key_len, value_len, state, action, n, code;
    FITSCard s = { h, log, metadata, (const char *)key, (const char *)value };
    if (!vive_fits_card(line, 80, key, sizeof(key), value, sizeof(value), &tag, &key_len, &value_len) ||
        !vive_fits_card_step(tag, key, key_len, value, value_len, h->state, h->naxis_index, h->naxis, &state, &action, &n) ||
        !vive_fits_apply_card((uintptr_t)&s, action, n, state, h->naxis_index, value[0], metadata != NULL, &code))
        return AVERROR_INVALIDDATA;
    return (int)(int64_t)code;
}
