/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Exercise the big-endian adapter with real, independent Vive plane outputs. */
#include <assert.h>
#include <string.h>
#define HAVE_BIGENDIAN 1
#include "ima_frame.h"

int main(void)
{
    const uint8_t block[] = {
        0x34, 0x12, 2, 0, 0xba, 0xdc, 17, 0,
        0x70, 0x14, 0x82, 0xe5, 0x32, 0xb9, 0x5a, 0x0f
    };
    uint8_t left[23], right[27], little[18];
    uint8_t *planes[] = { left + 1, right + 3 };
    memset(left, 0x5c, sizeof(left));
    memset(right, 0x5c, sizeof(right));
    assert(vive_ima_frame(block, planes, 9, 2) == sizeof(block));
    for (unsigned ch = 0; ch < 2; ++ch) {
        uint64_t written;
        assert(vive_decode_ima_wav_plane(block, sizeof(block), little, sizeof(little), 2, ch, &written));
        assert(written == sizeof(little));
        for (size_t n = 0; n < sizeof(little); n += 2) {
            assert(planes[ch][n] == little[n + 1] && planes[ch][n + 1] == little[n]);
        }
        assert(planes[ch][-1] == 0x5c && planes[ch][18] == 0x5c);
    }
}
