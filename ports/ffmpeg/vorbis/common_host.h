/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg Vorbis I common code by Denes Balatoni and Oded Shimon. */
#include "vorbis_checked.h"
#include "vorbis_span.h"
#include "libavutil/avassert.h"

unsigned int ff_vorbis_nth_root(unsigned int entries, unsigned int dimensions)
{
    uint64_t root;
    av_assert0(vive_vorbis_nth_root(entries, dimensions, &root));
    return root;
}

int ff_vorbis_len2vlc(uint8_t *lengths, uint32_t *codes, unsigned count)
{
    uint32_t exits[33] = { 0 };
    uint64_t valid;
    if (!vive_vorbis_codewords(VORBIS_READ(lengths, count), VORBIS_WRITE(codes, count),
                               VORBIS_WRITE(exits, 33), HAVE_BIGENDIAN, &valid) || !valid)
        return AVERROR_INVALIDDATA;
    return 0;
}

int ff_vorbis_ready_floor1_list(void *logctx, vorbis_floor1_entry *list, int count)
{
    uint64_t valid;
    if (!vive_vorbis_floor_neighbors(VORBIS_WRITE(list, count), count, HAVE_BIGENDIAN, &valid) || !valid) {
        av_log(logctx, AV_LOG_ERROR, "Duplicate value found in floor 1 X coordinates\n");
        return AVERROR_INVALIDDATA;
    }
    return 0;
}

void ff_vorbis_floor1_render_list(vorbis_floor1_entry *list, int count,
                                  uint16_t *levels, int *flags,
                                  int multiplier, float *out, int samples)
{
    av_assert0(vive_vorbis_floor_render(VORBIS_READ(list, count), VORBIS_READ(levels, count),
                                        VORBIS_READ(flags, count), VORBIS_READ(ff_vorbis_floor1_inverse_db_table, 256),
                                        VORBIS_WRITE(out, samples), count, multiplier, samples, HAVE_BIGENDIAN));
}
