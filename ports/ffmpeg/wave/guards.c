/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "../media.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

bool vive_wav_stream_extent(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wav_stream_frames(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);

int main(void)
{
    const uint8_t s24[] = {0,0,128, 255,255,255, 255,255,127};
    const uint8_t s32[] = {0,0,0,128, 0,255,255,255, 0,255,255,127};
    uint8_t out[96], untouched[sizeof(out)];
    memset(untouched, 0x9c, sizeof(untouched));
    memcpy(out, untouched, sizeof(out));
    uint64_t n = 77;
    assert(!vive_wav_pcm_convert(s24, 4, out + 1, 12, 24, 32, &n));
    assert(!vive_wav_pcm_convert(s24, 9, out + 1, 11, 24, 32, &n));
    assert(!vive_wav_pcm_convert(s24, 9, out + 1, 12, 20, 32, &n));
    assert(!vive_wav_pcm_convert(out + 2, 9, out + 1, 12, 24, 32, &n));
    assert(!memcmp(out, untouched, sizeof(out)) && n == 77);
    assert(vive_wav_pcm_convert(s24, 9, out + 1, 12, 24, 32, &n));
    assert(n == 12 && !memcmp(out + 1, s32, 12) && out[0] == 0x9c && out[13] == 0x9c);

    memcpy(out, untouched, sizeof(out));
    n = 77;
    assert(!vive_wav_header_bits(out, 67, 1, 1, 8000, 24, 9, &n));
    assert(!vive_wav_header_bits(out, 96, 1, 2, 8000, 24, 9, &n));
    assert(!vive_wav_header_bits(out, 96, 1, 1, 8000, 24, UINT32_MAX, &n));
    assert(!vive_wav_header_layout(out, 96, 1, 2, 8000, 24, 4, 12, &n));
    assert(!memcmp(out, untouched, sizeof(out)) && n == 77);

    uint8_t wave[78] = {0};
    assert(vive_wav_header_bits(wave, 68, 1, 1, 8000, 24, sizeof(s24), &n) && n == 68);
    memcpy(wave + n, s24, sizeof(s24));
    n = 77;
    assert(!vive_wav_demux(wave, 77, out, 28, &n));  /* missing odd data pad */
    assert(!vive_wav_demux(wave, 78, out, 23, &n));
    assert(!memcmp(out, untouched, sizeof(out)) && n == 77);
    assert(vive_wav_demux(wave, 78, out + 1, 28, &n) && n == 28);
    assert(out[0] == 0x9c && out[29] == 0x9c && out[1+12] == 3 && out[1+24] == 4);
    assert(vive_wav_demux(wave, 78, out + 1, 24, &n) && n == 24);

    uint64_t ready = 55, carry = 66, left = 77;
    assert(vive_wav_stream_extent(1,2,6,12,&ready) && ready == 6);
    assert(!vive_wav_stream_extent(1,2,6,8,&ready) && ready == 6);
    assert(vive_wav_stream_frames(6,12,4,5,&ready,&carry,&left));
    assert(ready == 6 && carry == 3 && left == 7);
    assert(!vive_wav_stream_frames(6,UINT64_MAX,1,UINT64_MAX,&ready,&carry,&left));
    assert(ready == 6 && carry == 3 && left == 7);
    puts("conversion, mux, demux, streaming canaries passed");
    return 0;
}
