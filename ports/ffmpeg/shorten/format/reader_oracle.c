/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/golomb.h"

#ifdef SHN_PROBE
#include <stdio.h>
#include "libavformat/demux.h"
#include "libavutil/mem.h"

/* Probe using the complete registered format table in an ordinary executable.
 * The distribution's x86 SIMD objects can be linked into executables even when
 * their statically addressed constants cannot be loaded in a shared library. */
int main(void)
{
    const FFInputFormat *fmt = ffifmt(av_find_input_format("shn"));
    uint8_t record[4];
    while (fread(record, 1, sizeof(record), stdin) == sizeof(record)) {
        unsigned size = AV_RB32(record);
        uint8_t *data = av_mallocz(size + AVPROBE_PADDING_SIZE);
        if (!data || fread(data, 1, size, stdin) != size)
            return 1;
        AVProbeData probe = { .filename="media.bin", .buf=data, .buf_size=size };
        AV_WB32(record, fmt->read_probe(&probe));
        fwrite(record, 1, sizeof(record), stdout);
        av_free(data);
    }
    return ferror(stdin) || ferror(stdout);
}
#else
uint32_t native_short_rice(const uint8_t *data, int limit, int pos, int width, int signed_value, int *end)
{
    GetBitContext gb;
    if (init_get_bits(&gb, data, limit) < 0)
        return UINT32_MAX;
    gb.index = pos;
    uint32_t value = signed_value ? (uint32_t)get_sr_golomb_shorten(&gb, width) : get_ur_golomb_shorten(&gb, width);
    *end = gb.index;
    return value;
}
#endif
