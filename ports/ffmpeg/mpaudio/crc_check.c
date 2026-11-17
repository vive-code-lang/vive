/* Compare the public CRC residue, including its byte order in FFmpeg diagnostics. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include "libavutil/crc.h"
#include "libavutil/intreadwrite.h"

bool vive_mpa_protected_crc(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_flac_crc8(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_flac_crc16(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);

static uint16_t bit(uint16_t state, int input)
{
    return (uint16_t)(state << 1) ^ (((state >> 15) ^ input) ? 0x8005 : 0);
}

int main(void)
{
    const AVCRC *table = av_crc_get_table(AV_CRC_16_ANSI);
    const AVCRC *table8 = av_crc_get_table(AV_CRC_8_ATM);
    uint8_t data[280], tail[4];
    uint64_t got, chunk;
    uint32_t random = 1;
    for (unsigned i = 0; i < sizeof(data); ++i) {
        random = random * 1664525u + 1013904223u;
        data[i] = random >> 24;
    }
    unsigned cases = 0, chunks = 0;
    for (unsigned offset = 0; offset < 8; ++offset) {
        const uint8_t *buf = data + offset;
        uint16_t valid = 0xffff;
        for (int i = 0; i < 16; ++i)
            valid = bit(valid, (buf[2+i/8] >> (7-i%8)) & 1);
        for (int bits = 0; bits <= 2048; ++bits) {
            int n = bits >> 3, r = bits & 7;
            uint32_t prefix = av_crc(table, av_crc(table, UINT16_MAX, buf+2, 2), buf+6, n);
            for (unsigned bad = 0; bad < 2; ++bad) {
                uint32_t expected = valid ^ bad;
                AV_WB32(tail, ((buf[6+n] & (0xff00U >> r)) << 24) + ((expected << 16) >> r));
                uint32_t oracle = av_crc(table, prefix, tail, 3);
                assert(!!oracle == bad);
                assert(vive_mpa_protected_crc(buf, 7+n, bits, expected, &got) && got == oracle);
                ++cases;
            }
            valid = bit(valid, (buf[6+n] >> (7-r)) & 1);
        }
        for (int n = 0; n <= 256; ++n) {
            uint16_t seed = 307 * n;
            unsigned oracle = av_crc(table, av_bswap16(seed), buf, n);
            assert(vive_flac_crc8(buf,n,0,n,&got) && got == av_crc(table8,0,buf,n));
            assert(vive_flac_crc16(buf,n,0,n/2,seed,&chunk));
            assert(vive_flac_crc16(buf,n,n/2,n,chunk,&got) && got == av_bswap16(oracle));
            ++chunks;
        }
    }
    printf("%u protected CRC residues, %u FLAC CRC8/CRC16 split updates\n", cases, chunks);
}
