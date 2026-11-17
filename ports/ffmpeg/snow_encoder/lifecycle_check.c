/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "lifecycle_api.h"
#include <math.h>
#include <stdio.h>
#include <string.h>

static unsigned width, height, offsets[3];
static int alloc_status;

bool vsel_resize(uint64_t frame, uint64_t w, uint64_t h)
{
    width = w;
    height = h;
    return true;
}

bool vsel_alloc_buffer(uint64_t ctx, uint64_t frame, uint64_t *status)
{
    *status = (int64_t)alloc_status;
    return width == 116 && height == 84;
}

bool vsel_frame_plane(uint64_t frame, uint64_t plane, uint64_t *present, uint64_t *stride)
{
    *present = plane < 3;
    *stride = plane ? 48 : 128;
    return true;
}

bool vsel_move_origin(uint64_t frame, uint64_t plane, uint64_t offset)
{
    offsets[plane] = offset;
    return true;
}

bool vser_log2(uint64_t raw, uint64_t *bits)
{
    double input, result;
    memcpy(&input, &raw, sizeof(input));
    result = log2(input);
    memcpy(bits, &result, sizeof(result));
    return true;
}

bool vser_lrint(uint64_t raw, uint64_t *value)
{
    double input;
    memcpy(&input, &raw, sizeof(input));
    *value = (int64_t)lrint(input);
    return true;
}

static int frame_buffers(void)
{
    uint64_t status;
    for (unsigned shift = 0; shift <= 2; shift++) {
        if (!vive_snow_enc_buffer(0, 0, 84, 52, shift, shift, 16, &status) || status ||
            width != 84 || height != 52 || offsets[0] != 16*128+16 ||
            offsets[1] != (16U>>shift)*49 || offsets[2] != offsets[1]) return 1;
    }
    alloc_status = -12;
    return !vive_snow_enc_buffer(0, 0, 84, 52, 2, 2, 16, &status) ||
           (int32_t)status != -12 || width != 116 || height != 84;
}

static int complexity(void)
{
    enum { width = 3, height = 3, stride = 5 };
    const int32_t source[] = { -32769, -32768, -1, 99999, 0, 32768, 32767, -65535,
                               99999, 0, 0, 101, -211 };
    int16_t copy[sizeof(source)/sizeof(*source)];
    const uint16_t one = 1;
    const bool big = *(const uint8_t *)&one == 0;
    uint64_t actual;
    unsigned expect = 0;
    memset(copy, 0xab, sizeof(copy));
    if (!vive_snow_enc_copy_band((const uint8_t *)source, sizeof(source), (uint8_t *)copy,
                                 sizeof(copy), width, height, stride, big)) return 1;
    for (unsigned i = 0; i < sizeof(copy)/sizeof(*copy); i++) {
        if (i%stride < width) {
            int v = (int16_t)source[i];
            if (v != copy[i]) return 1;
            expect += (unsigned)(v < 0 ? -v : v)*1031 >> 16;
        } else if ((uint16_t)copy[i] != 0xabab) return 1;
    }
    return !vive_snow_enc_band_sum((const uint8_t *)copy, sizeof(copy), width, height,
                                   stride, 1031, big, &actual) || actual != expect;
}

int main(void)
{
    if (frame_buffers() || complexity()) return 1;
    for (int q = 1; q <= 32768; q++) {
        uint64_t actual;
        int expected = lrint(32 * log2(q / 118.0f)) + 244;
        if (!vive_snow_enc_qlog(q, &actual) || (int32_t)actual != expected) return 1;
    }
    puts("Snow encoder: 32768 quantizer conversions, padded frame origins, allocation error and strided band complexity matched");
    return 0;
}
