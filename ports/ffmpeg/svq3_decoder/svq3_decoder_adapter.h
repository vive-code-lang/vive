/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ff_bitstream_state.h"
#include "libavutil/avassert.h"
#ifdef VIVE_SVQ3_DECODER_LOCAL
#include VIVE_SVQ3_DECODER_LOCAL
#else
#include "svq3_decoder.h"
#endif

static inline int ff_vive_svq3_block(GetBitContext *gb, int16_t *block, int index, int type)
{
    uint8_t state[24];
    uint64_t fault;
    size_t extent = type == 0 ? 241 : type == 3 ? 49 : 16;
    vive_ff_load_bits(state, gb);
    av_assert0(vive_svq3_block(gb->buffer, get_bits_bytesize(gb, 1) + AV_INPUT_BUFFER_PADDING_SIZE,
                               state, sizeof(state), (uint8_t *)block, extent * sizeof(*block),
                               index, type, HAVE_BIGENDIAN, &fault));
    vive_ff_store_bits(gb, state);
    return fault ? -1 : 0;
}
