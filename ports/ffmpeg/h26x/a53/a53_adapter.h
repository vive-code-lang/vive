/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_a53.h>

int ff_alloc_a53_sei(const AVFrame *frame, size_t prefix_len, void **data, size_t *sei_size)
{
    AVFrameSideData *cc = frame ? av_frame_get_side_data(frame, AV_FRAME_DATA_A53_CC) : NULL;
    uint64_t wire, total;
    if (!cc) {
        *data = NULL;
        return 0;
    }
    if (!vive_a53_allocation(cc->size, prefix_len, &wire, &total) || total > SIZE_MAX) {
        *data = NULL;
        return AVERROR(ENOMEM);
    }
    *sei_size = wire;
    *data = av_mallocz(total);
    if (!*data)
        return AVERROR(ENOMEM);
    if (!vive_a53_write(cc->data, cc->size, (uint8_t *)*data + prefix_len, *sei_size)) {
        av_freep(data);
        return AVERROR_INVALIDDATA;
    }
    return 0;
}

int ff_parse_a53_cc(AVBufferRef **pbuf, const uint8_t *data, int size)
{
    const size_t old = *pbuf ? (*pbuf)->size : 0;
    const int max_input = (INT_MAX - FFMAX(7, AV_INPUT_BUFFER_PADDING_SIZE * 8) - 1) / 8;
    uint8_t captions[31 * 3];
    uint64_t count, total;
    int ret;
    if (!vive_a53_read(data, FFMAX(0, size), captions, sizeof(captions),
                       old, max_input, &count, &total))
        return AVERROR_INVALIDDATA;
    if (!count)
        return 0;
    ret = av_buffer_realloc(pbuf, total);
    if (ret < 0)
        return ret;
    memcpy((*pbuf)->data + old, captions, total - old);
    return count;
}
