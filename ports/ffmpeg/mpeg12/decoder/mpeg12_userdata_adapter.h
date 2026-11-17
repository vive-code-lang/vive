/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int mpeg_decode_a53_cc(AVCodecContext *av, const uint8_t *data, int size)
{
    static const char *const labels[] = {NULL, "A/53 Part 4", "SCTE-20", "DVD", "Dish Network"};
    Mpeg1Context *s = av->priv_data;
    uint64_t format, bytes, offset;
    size_t extent = (size_t)size + AV_INPUT_BUFFER_PADDING_SIZE;
    if (!vive_mpeg12_caption_plan(data, extent, size, s->cc_format, &format, &bytes, &offset))
        return AVERROR_INVALIDDATA;
    if (format == CC_FORMAT_SCTE20) {
        GetBitContext gb;
        int ret = init_get_bits8(&gb, data + 2, size - 2);
        if (ret < 0)
            return ret;
    }
    if (bytes) {
        size_t old = s->a53_buf_ref ? s->a53_buf_ref->size : 0;
        if (old + bytes > 3 * A53_MAX_CC_COUNT)
            return AVERROR(EINVAL);
        if (av_buffer_realloc(&s->a53_buf_ref, old + bytes) >= 0)
            vive_mpeg12_caption_write(data, extent, s->a53_buf_ref->data + old, bytes, size,
                                      format, offset, s->slice.c.top_field_first);
        mpeg_set_cc_format(av, format, labels[format]);
    }
    return !!format;
}

static void mpeg_decode_user_data(AVCodecContext *av, const uint8_t *data, int size)
{
    Mpeg1Context *s = av->priv_data;
    uint64_t product, afd, stereo;
    if (!vive_mpeg12_user_tags(data, size, size, &product, &afd, &stereo))
        return;
    if (product)
        s->tmpgexs = 1;
    if (afd < 16) {
        s->has_afd = 1;
        s->afd = afd;
    }
    if (stereo) {
        s->has_stereo3d = 1;
        switch (stereo) {
        case 3:  s->stereo3d_type = AV_STEREO3D_SIDEBYSIDE; break;
        case 4:  s->stereo3d_type = AV_STEREO3D_TOPBOTTOM; break;
        case 8:  s->stereo3d_type = AV_STEREO3D_2D; break;
        case 35: s->stereo3d_type = AV_STEREO3D_SIDEBYSIDE_QUINCUNX; break;
        }
    }
    mpeg_decode_a53_cc(av, data, size);
}
