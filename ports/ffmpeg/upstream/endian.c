/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Exercise the native-endian boundary on hosts of either byte order. */
#include <assert.h>
#include <string.h>
#define HAVE_BIGENDIAN 1
#include "vive_pcm.h"

int main(void)
{
    enum { samples = 1027 };
    uint8_t le[2 * samples], be[2 * samples], codes[samples], expected[samples];
    uint8_t decoded[2 * samples], reference[2 * samples];
    vive_g711_bulk *encode[] = { vive_encode_alaw, vive_encode_mulaw };
    vive_g711_bulk *decode[] = { vive_decode_alaw, vive_decode_mulaw };

    for (int i = 0; i < samples; ++i) {
        uint16_t value = (uint16_t)(i * 40503U + 337U);
        le[2 * i] = be[2 * i + 1] = (uint8_t)value;
        le[2 * i + 1] = be[2 * i] = (uint8_t)(value >> 8);
    }
    for (int law = 0; law < 2; ++law) {
        uint64_t written;
        assert(encode[law](le, sizeof(le), expected, samples, &written) && written == samples);
        assert(vive_pcm_encode(encode[law], be, codes, samples) == 0);
        assert(!memcmp(codes, expected, samples));
        assert(decode[law](codes, samples, reference, sizeof(reference), &written) && written == sizeof(reference));
        assert(vive_pcm_decode(decode[law], codes, decoded, samples) == 0);
        for (int i = 0; i < samples; ++i) {
            assert(decoded[2 * i] == reference[2 * i + 1]);
            assert(decoded[2 * i + 1] == reference[2 * i]);
        }
    }
}
