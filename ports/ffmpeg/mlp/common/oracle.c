/* SPDX-License-Identifier: LGPL-2.1-or-later */
#undef NDEBUG
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavcodec/mlp.h"
#include "libavcodec/mlp_parse.h"
#define ff_mlp_read_major_sync checked_major
#include "major_adapter.h"
#undef ff_mlp_read_major_sync

static uint32_t rng = 913;
static uint32_t next(void)
{
    rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
    return rng;
}

int main(void)
{
    unsigned sums = 0, accepted = 0;
    uint8_t wire[128 + AV_INPUT_BUFFER_PADDING_SIZE];
    av_log_set_level(AV_LOG_QUIET);
    ff_mlp_init_crc();
    for (unsigned i = 0; i < 8192; i++) {
        for (unsigned j = 0; j < sizeof(wire); j++) wire[j] = next();
        unsigned n = i % 121;
        uint64_t w;
        assert(vive_mlp_parity(wire,n,&w) && w == ff_mlp_calculate_parity(wire,n));
        sums++;
        if (n) {
            assert(vive_mlp_checksum8(wire,n,&w) && w == ff_mlp_checksum8(wire,n));
            sums++;
        }
        if (n >= 2) {
            unsigned bits = n*8 - (i & 7) - 2;
            assert(vive_mlp_checksum16(wire,n,&w) && w == ff_mlp_checksum16(wire,n));
            assert(vive_mlp_restart_checksum(wire,n,bits,&w) && w == ff_mlp_restart_checksum(wire,bits));
            sums += 2;
        }
        unsigned variant = i % 9;
        wire[0] = 0xf8; wire[1] = 0x72; wire[2] = variant == 3 ? 0x60 : 0x6f;
        wire[3] = variant == 4 ? 0 : (i & 1 ? 0xba : 0xbb);
        unsigned size = 28;
        if (AV_RB32(wire) == 0xf8726fba && (wire[25] & 1)) size += 2 + 2 * (wire[26] >> 4);
        AV_WL16(wire + size - 2, ff_mlp_checksum16(wire, size - 2));
        if (variant == 1) wire[size-1] ^= 1;
        int extent = variant == 2 ? next() % size : size;
        GetBitContext a, b;
        MLPHeaderInfo sa, sb;
        memset(&sa,0xa5,sizeof(sa)); memset(&sb,0xa5,sizeof(sb));
        assert(!init_get_bits8(&a,wire,extent) && !init_get_bits8(&b,wire,extent));
        int stock = ff_mlp_read_major_sync(NULL,&sa,&a), checked = checked_major(NULL,&sb,&b);
        if (stock != checked || memcmp(&sa,&sb,sizeof(sa)) || get_bits_count(&a) != get_bits_count(&b)) {
            fprintf(stderr,"case %u tag %02x extent %d: stock=%d/%d, checked=%d/%d\n",
                    i,wire[3],extent,stock,get_bits_count(&a),checked,get_bits_count(&b));
            return 1;
        }
        accepted += stock == 0;
    }
    printf("%u checksums and 8192 major headers matched (%u accepted)\n",sums,accepted);
    return 0;
}
