/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "fits_vive.h"
#include "libavutil/intfloat.h"

/* The shared parser owns the FITS card grammar and state transitions.
 * This boundary projects accepted fields into FFmpeg's FITSHeader and
 * uses the same libc decimal conversion as the original header reader. */
int avpriv_fits_header_parse_line(void *avcl, FITSHeader *h, const uint8_t line[80], AVDictionary ***metadata)
{
    uint8_t key[9], value[72];
    uint64_t tag, key_len, value_len, state, action, n;
    if (!vive_fits_card(line, 80, key, sizeof(key), value, sizeof(value), &tag, &key_len, &value_len) ||
        !vive_fits_card_step(tag, key, key_len, value, value_len, h->state, h->naxis_index, h->naxis, &state, &action, &n))
        return AVERROR_INVALIDDATA;
    double x;
    switch (action) {
    case 1:
        if (value[0] == 'F') av_log(avcl, AV_LOG_WARNING, "not a standard FITS file\n");
        break;
    case 2: h->image_extension = n; break;
    case 3: h->bitpix = (int64_t)n; break;
    case 4: h->naxis = n; break;
    case 5: h->naxisn[h->naxis_index++] = n; break;
    case 6: h->blank = n; h->blank_found = 1; break;
    case 7:
        if (sscanf((const char *)value, "%lf", &x) == 1) {
            if (x <= 0) return AVERROR_INVALIDDATA;
            h->bscale = x;
        }
        break;
    case 8:
        if (sscanf((const char *)value, "%lf", &x) == 1) h->bzero = x;
        break;
    case 9: h->rgb = 1; break;
    case 10:
        if (sscanf((const char *)value, "%lf", &x) == 1) {
            h->data_max = x;
            h->data_max_found = 1;
        }
        break;
    case 11:
        if (sscanf((const char *)value, "%lf", &x) == 1) {
            h->data_min = x;
            h->data_min_found = 1;
        }
        break;
    case 12: return 1;
    case 13: h->groups = n; break;
    case 14: h->gcount = n; break;
    case 15: h->pcount = n; break;
    }
    h->state = state;
    return metadata && action != 1 && action != 2 ? av_dict_set(*metadata, (const char *)key, (const char *)value, 0) : 0;
}
