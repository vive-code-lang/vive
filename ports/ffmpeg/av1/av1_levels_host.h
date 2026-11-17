/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "av1_level_rows.h"
#include "value-results/vive_av1_guess_level.h"

const AV1LevelDescriptor *ff_av1_guess_level(int64_t bitrate, int tier, int width, int height,
                                             int tiles, int tile_cols, float fps)
{
    struct vive_av1_guess_level_result r = vive_av1_guess_level(bitrate, tier, width, height, tiles, tile_cols,
                                                               av_float2int(fps));
    return r.ok && r.out_index < FF_ARRAY_ELEMS(av1_levels) ? &av1_levels[r.out_index] : NULL;
}
