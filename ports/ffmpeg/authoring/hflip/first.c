/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

static bool overlaps(const void *a, size_t a_len, const void *b, size_t b_len)
{
    if (!a_len || !b_len)
        return false;
    uintptr_t x = (uintptr_t)a, y = (uintptr_t)b;
    return x <= y ? y - x < a_len : x - y < b_len;
}

bool vive_hflip_row(const uint8_t *src, size_t src_len, uint8_t *dst,
                    size_t dst_len, uint64_t pixels, uint64_t pixel_bytes,
                    uint64_t *written)
{
    if (pixel_bytes != 1 && pixel_bytes != 3)
        return false;
    if (pixels > SIZE_MAX / pixel_bytes || pixels > UINT64_MAX / pixel_bytes)
        return false;
    uint64_t bytes = pixels * pixel_bytes;
    if (bytes > src_len || bytes > dst_len || !written ||
        (src_len && !src) || (dst_len && !dst))
        return false;
    if (overlaps(src, src_len, dst, dst_len) ||
        overlaps(src, src_len, written, sizeof(*written)) ||
        overlaps(dst, dst_len, written, sizeof(*written)))
        return false;

    const size_t length = (size_t)bytes;
    if (pixel_bytes == 1) {
        for (size_t i = 0; i < length; ++i)
            dst[i] = src[length - 1 - i];
    } else {
        for (size_t i = 0; i < length; i += 3)
            memcpy(dst + i, src + (length - i - 3), 3);
    }
    memcpy(written, &bytes, sizeof(bytes));
    return true;
}
