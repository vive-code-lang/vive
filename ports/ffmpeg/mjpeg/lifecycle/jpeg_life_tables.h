/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "jpeg_life_vive.h"
#include "jpeg_life_data.h"

bool ff_vive_jlife_free_vlc(uint64_t decoder, uint64_t cls, uint64_t id)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)decoder;
    ff_vlc_free(&s->vlcs[cls][id]);
    return true;
}

bool ff_vive_jlife_build_vlc(uint64_t decoder, uint64_t cls, uint64_t id,
                             uint64_t table, uint64_t ac, uint64_t *status)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)decoder;
    const uint8_t *data = jpeg_defaults[table].data;
    *status = (int64_t)ff_mjpeg_build_vlc(&s->vlcs[cls][id], data, data + 17, ac, s->avctx);
    return true;
}

bool ff_vive_jlife_publish_table(uint64_t decoder, uint64_t cls, uint64_t id, uint64_t table)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)decoder;
    return vive_mjpeg_life_store_table(jpeg_defaults[table].data + 1, jpeg_defaults[table].size,
                                       s->raw_huffman_lengths[cls][id], sizeof(s->raw_huffman_lengths[cls][id]),
                                       s->raw_huffman_values[cls][id], sizeof(s->raw_huffman_values[cls][id]));
}

static int init_default_huffman_tables(MJpegDecodeContext *s)
{
    uint64_t status;
    return vive_mjpeg_life_defaults((uintptr_t)s, &status) ? (int)status : AVERROR_INVALIDDATA;
}
