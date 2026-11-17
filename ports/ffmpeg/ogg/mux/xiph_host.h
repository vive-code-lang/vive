/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "xiph_abi.h"

int avpriv_split_xiph_headers(const uint8_t *extra, int size, int first, const uint8_t *headers[3],
                             int lengths[3])
{
    uint64_t at[3], n[3], starts, sizes, status;
    if (!vive_xiph_split_headers(extra, size > 0 ? size : 0, (int64_t)first, AVERROR_INVALIDDATA,
            &at[0], &n[0], &at[1], &n[1], &at[2], &n[2], &starts, &sizes, &status))
        return AVERROR_INVALIDDATA;
    for (unsigned i = 0; i < starts; ++i)
        headers[i] = extra + at[i];
    for (unsigned i = 0; i < sizes; ++i)
        lengths[i] = n[i];
    return (int)status;
}
