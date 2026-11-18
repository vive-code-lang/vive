/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "raw_tile_api.h"
#include "prores_raw_books.h"

typedef struct {
    AVFrame *frame;
    ProresDSPContext *dsp;
} ViveRawTile;

bool ff_vive_raw_put(uint64_t handle, uint64_t x, uint64_t y, uint64_t second_row,
                     uint8_t *block, size_t block_bytes, const uint8_t *matrix, size_t matrix_bytes)
{
    ViveRawTile *job = (void *)(uintptr_t)handle;
    const ptrdiff_t stride = job->frame->linesize[0];
    const ptrdiff_t pitch = stride >> 1;
    uint16_t *row = (uint16_t *)(job->frame->data[0] + (ptrdiff_t)y * stride);
    job->dsp->idct_put_bayer(row + x + (second_row ? pitch : 0), pitch,
                             (int16_t *)block, (const int16_t *)matrix);
    return true;
}

static int decode_tile(AVCodecContext *avctx, TileContext *tile, AVFrame *frame)
{
    ProResRAWContext *s = avctx->priv_data;
    const size_t size = bytestream2_size(&tile->gb);
    LOCAL_ALIGNED_32(int16_t, block, [64 * 16]);
    LOCAL_ALIGNED_32(int16_t, matrix, [64]);
    ViveRawTile job = {frame, &s->prodsp};
    /* FFmpeg's selected bit reader determines which padding bits are visible
       in a final incomplete codeword. */
    const unsigned reader = UNCHECKED_BITSTREAM_READER ? 0 : CACHED_BITSTREAM_READER ? 1 :
                            HAVE_FAST_64BIT ? 2 : 3;
    uint64_t status;
    if (!vive_prores_raw_decode_tile((uintptr_t)&job, tile->gb.buffer_start,
                                    size + AV_INPUT_BUFFER_PADDING_SIZE, s->scan, sizeof(s->scan),
                                    s->qmat, sizeof(s->qmat), (uint8_t *)block, 64 * 16 * sizeof(*block),
                                    (uint8_t *)matrix, 64 * sizeof(*matrix), size, avctx->width,
                                    tile->log2_nb_blocks, tile->x, tile->y, HAVE_BIGENDIAN, reader, &status))
        return AVERROR_INVALIDDATA;
    if (status == 2)
        av_log(avctx, AV_LOG_ERROR, "tile %d/%d decoding error\n", tile->x, tile->y);
    return status ? AVERROR_INVALIDDATA : 0;
}
