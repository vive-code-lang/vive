/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int snow_read(RangeCoder *c, uint8_t *model, int kind, int arg)
{
    const size_t left = c->bytestream < c->bytestream_end ? c->bytestream_end - c->bytestream : 0;
    uint64_t number = 0, low = 0, range = 0, read = 0, over = 0;
    vive_snow_read_code(c->bytestream, left, c->zero_state, sizeof(c->zero_state),
                        c->one_state, sizeof(c->one_state), model, kind ? 32 : 1,
                        (uint32_t)c->low, (uint32_t)c->range, (uint32_t)c->overread, kind,
                        arg, (uint32_t)AVERROR_INVALIDDATA, &number, &low, &range, &read, &over);
    c->low = (int)low; c->range = (int)range; c->bytestream += read; c->overread = (int)over;
    return (int32_t)number;
}
