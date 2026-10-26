/* Exercise the native big-endian adapter on a little-endian build host. */
#include <assert.h>
#include <stdint.h>
#include <string.h>
#include "config.h"
#include "libavutil/intreadwrite.h"

static uint16_t read_be(const uint8_t *p) { return (uint16_t)(p[0] << 8 | p[1]); }
static uint16_t read_le(const uint8_t *p) { return (uint16_t)(p[1] << 8 | p[0]); }
static void write_be(uint8_t *p, uint16_t v) { p[0] = (uint8_t)(v >> 8); p[1] = (uint8_t)v; }
static void write_le(uint8_t *p, uint16_t v) { p[1] = (uint8_t)(v >> 8); p[0] = (uint8_t)v; }
#undef HAVE_BIGENDIAN
#define HAVE_BIGENDIAN 1
#undef AV_RN16
#undef AV_WN16
#undef AV_RL16
#undef AV_WL16
#define AV_RN16 read_be
#define AV_WN16 write_be
#define AV_RL16 read_le
#define AV_WL16 write_le
#include "volume_plane.h"

int main(void) {
    const int16_t values[] = {-32768, -1025, -3, -1, 0, 1, 3, 1025, 32767};
    const size_t count = sizeof values / sizeof *values;
    const int gains[] = {0, 128, 384, 65536};
    uint8_t src[sizeof values + 2], dst[sizeof src], same[sizeof src];
    for (size_t g=0; g<sizeof gains/sizeof *gains; ++g) {
        memset(src, 0xa3, sizeof src); memset(dst, 0xc4, sizeof dst);
        for (size_t i=0; i<count; ++i) write_be(src + 1 + 2*i, (uint16_t)values[i]);
        memcpy(same, src, sizeof src);
        assert(vive_volume_plane(dst+1, src+1, count, gains[g]) == 0);
        assert(vive_volume_plane(same+1, same+1, count, gains[g]) == 0);
        for (size_t i=0; i<count; ++i) {
            int64_t v=((int64_t)values[i]*gains[g] + 128) >> 8;
            int16_t want=(int16_t)(v > 32767 ? 32767 : v < -32768 ? -32768 : v);
            assert(read_be(dst+1+2*i) == (uint16_t)want && read_be(same+1+2*i) == (uint16_t)want);
            assert(read_be(src+1+2*i) == (uint16_t)values[i]);
        }
        assert(dst[0]==0xc4 && dst[sizeof dst-1]==0xc4 && same[0]==0xa3 && same[sizeof same-1]==0xa3);
    }
    return 0;
}
