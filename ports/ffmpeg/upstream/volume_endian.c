/* Check native big-endian S16 views on a little-endian build host. */
#include <assert.h>
#include <string.h>
#include "volume_vive.h"

static uint16_t read_be(const uint8_t *p) { return (uint16_t)(p[0] << 8 | p[1]); }
static void write_be(uint8_t *p, uint16_t v) { p[0] = v >> 8; p[1] = v; }

int main(void)
{
    const int16_t values[] = {-32768, -1025, -3, -1, 0, 1, 3, 1025, 32767};
    const int gains[] = {0, 128, 384, 65536};
    uint8_t src[sizeof values + 2], dst[sizeof src], same[sizeof src];
    for (size_t g = 0; g < sizeof gains / sizeof *gains; ++g) {
        uint64_t written;
        memset(src, 0xa3, sizeof src);
        memset(dst, 0xc4, sizeof dst);
        for (size_t i = 0; i < sizeof values / sizeof *values; ++i)
            write_be(src + 1 + 2*i, (uint16_t)values[i]);
        memcpy(same, src, sizeof src);
        assert(vive_volume_plane(src+1, sizeof values, dst+1, sizeof values, 1, 1, gains[g], 0, 0, &written));
        assert(written == sizeof values);
        assert(vive_volume_plane(NULL, 0, same+1, sizeof values, 1, 1, gains[g], 0, 0, &written));
        for (size_t i = 0; i < sizeof values / sizeof *values; ++i) {
            int64_t v = ((int64_t)values[i] * gains[g] + 128) >> 8;
            int16_t want = v > 32767 ? 32767 : v < -32768 ? -32768 : v;
            assert(read_be(dst+1+2*i) == (uint16_t)want && read_be(same+1+2*i) == (uint16_t)want);
            assert(read_be(src+1+2*i) == (uint16_t)values[i]);
        }
        assert(dst[0] == 0xc4 && dst[sizeof dst-1] == 0xc4);
        assert(same[0] == 0xa3 && same[sizeof same-1] == 0xa3);
    }
    return 0;
}
