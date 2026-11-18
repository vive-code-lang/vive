/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int getnpasses(Jpeg2000DecoderContext *s)
{
    uint64_t used, shift, value;
    av_assert0(vive_j2kp_passes(s->g.buffer, bytestream2_get_bytes_left(&s->g),
                                s->bit_index, &used, &shift, &value));
    bytestream2_skip(&s->g, used);
    s->bit_index = shift;
    return (int)value;
}

static int getlblockinc(Jpeg2000DecoderContext *s)
{
    uint64_t used, shift, value;
    av_assert0(vive_j2kp_lblock(s->g.buffer, bytestream2_get_bytes_left(&s->g),
                                s->bit_index, &used, &shift, &value));
    bytestream2_skip(&s->g, used);
    s->bit_index = shift;
    return (int)value;
}
