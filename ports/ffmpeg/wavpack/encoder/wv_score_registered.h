/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_encode_exports.h"

static uint32_t wv_score_mono(const int32_t *plane, size_t size, int count, int limit)
{
    uint64_t result;
    return vive_wv_search_score((const uint8_t *)plane, size, NULL, 0,
                                count, 1, (uint32_t)limit, HAVE_BIGENDIAN, &result)
           ? result : UINT32_MAX;
}

static uint32_t wv_score_stereo(const int32_t *left, size_t left_size,
                                const int32_t *right, size_t right_size,
                                int count, int limit)
{
    uint64_t result;
    return vive_wv_search_score((const uint8_t *)left, left_size,
                                (const uint8_t *)right, right_size,
                                count, 2, (uint32_t)limit, HAVE_BIGENDIAN, &result)
           ? result : UINT32_MAX;
}
