/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_RANGE_CODER_LOCAL
#include VIVE_RANGE_CODER_LOCAL
#else
#include "range_coder.h"
#endif

static inline int ff_vrac_start(RangeCoder *c, uint8_t *data, int size, int decoder, size_t prefix)
{
    uint64_t low, range, pos, end, hold, pending, overread;
    /* Decoding peeks at two padded bytes even when the logical size is 0 or 1. */
    av_assert0(vive_rac_start(data, prefix, size, decoder, &low, &range, &pos, &end, &hold, &pending, &overread));
    c->bytestream_start = data;
    c->bytestream = data + pos;
    c->bytestream_end = data + (ptrdiff_t)end;
    c->low = low;
    c->range = range;
    c->outstanding_count = pending;
    c->outstanding_byte = (int32_t)hold;
    return overread;
}

static inline void ff_vrac_store(RangeCoder *c, uint64_t low, uint64_t range, uint64_t hold,
                                 uint64_t count, uint64_t used)
{
    c->low = (int32_t)low;
    c->range = (int32_t)range;
    c->outstanding_byte = (int32_t)hold;
    c->outstanding_count = (int32_t)count;
    c->bytestream += used;
}

static inline void renorm_encoder(RangeCoder *c)
{
    uint64_t low, range, hold, count, used;
    av_assert0(vive_rac_renorm((uintptr_t)c->bytestream, c->low, c->range,
                               c->outstanding_byte, c->outstanding_count,
                               &low, &range, &hold, &count, &used));
    ff_vrac_store(c, low, range, hold, count, used);
}

static inline int get_rac_count(RangeCoder *c)
{
    uint64_t value;
    av_assert0(vive_rac_count(c->bytestream - c->bytestream_start, c->outstanding_byte,
                             c->outstanding_count, c->range, &value));
    return (int32_t)value;
}

static inline void put_rac(RangeCoder *c, uint8_t *state, int bit)
{
    uint64_t low, range, hold, count, used, model;
    av_assert2(*state && (c->range * *state >> 8) > 0 && (c->range * *state >> 8) < c->range);
    av_assert0(vive_rac_put((uintptr_t)c->bytestream, c->low, c->range, c->outstanding_byte,
                            c->outstanding_count, *state, bit, c->zero_state[*state], c->one_state[*state],
                            &low, &range, &hold, &count, &used, &model));
    ff_vrac_store(c, low, range, hold, count, used);
    *state = model;
}

static inline void ff_vrac_read_state(RangeCoder *c, uint64_t low, uint64_t range,
                                      uint64_t used, uint64_t virtual_bytes)
{
    c->low = (int32_t)low;
    c->range = (int32_t)range;
    c->bytestream += used;
    c->overread += virtual_bytes;
}

static inline void refill(RangeCoder *c)
{
    uint64_t low, range, used, over;
    av_assert0(vive_rac_refill((uintptr_t)c->bytestream, c->bytestream_end - c->bytestream,
                              c->low, c->range, &low, &range, &used, &over));
    ff_vrac_read_state(c, low, range, used, over);
}

static inline int get_rac(RangeCoder *c, uint8_t *state)
{
    uint64_t low, range, used, over, model, bit;
    av_assert0(vive_rac_get((uintptr_t)c->bytestream, c->bytestream_end - c->bytestream, c->low, c->range,
                            *state, c->zero_state[*state], c->one_state[*state],
                            &low, &range, &used, &over, &model, &bit));
    ff_vrac_read_state(c, low, range, used, over);
    *state = model;
    return bit;
}

static inline int ff_vrac_finish(RangeCoder *c, int version)
{
    uint64_t low, range, hold, count, used;
    av_assert0(vive_rac_finish((uintptr_t)c->bytestream, c->low, c->range, c->outstanding_byte,
                              c->outstanding_count, version, &low, &range, &hold, &count, &used));
    ff_vrac_store(c, low, range, hold, count, used);
    return c->bytestream - c->bytestream_start;
}
