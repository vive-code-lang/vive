/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg owns codeblock allocations and the bytestream, Surface owns segment
 * grouping, length syntax, terminators and each packet payload offset. */
#include "j2kp_segment_exports.h"

static Jpeg2000DecoderContext *j2kp_segment_stream(uint64_t handle)
{
    return (Jpeg2000DecoderContext *)(uintptr_t)handle;
}

static Jpeg2000Cblk *j2kp_segment_block(uint64_t handle)
{
    return (Jpeg2000Cblk *)(uintptr_t)handle;
}

bool ff_j2kp_pass_count(uint64_t stream, uint64_t *out)
{
    *out = (uint32_t)getnpasses(j2kp_segment_stream(stream));
    return true;
}

bool ff_j2kp_length_increment(uint64_t stream, uint64_t *out)
{
    *out = (uint32_t)getlblockinc(j2kp_segment_stream(stream));
    return true;
}

bool ff_j2kp_read_length(uint64_t stream, uint64_t bits, uint64_t *out)
{
    *out = (uint32_t)get_bits(j2kp_segment_stream(stream), bits);
    return true;
}

bool ff_j2kp_allocate_segments(uint64_t block, uint64_t lengths, uint64_t starts, uint64_t *status)
{
    Jpeg2000Cblk *b = j2kp_segment_block(block);
    int *new_start;
    b->nb_lengthinc = 0;
    b->nb_terminationsinc = 0;
    av_free(b->lengthinc);
    b->lengthinc = av_calloc(lengths, sizeof(*b->lengthinc));
    *status = (uint32_t)AVERROR(ENOMEM);
    if (!b->lengthinc)
        return true;
    new_start = av_realloc_array(b->data_start, starts, sizeof(*b->data_start));
    if (!new_start)
        return true;
    b->data_start = new_start;
    *status = 0;
    return true;
}

bool ff_j2kp_resize_data(uint64_t block, uint64_t size, uint64_t *available)
{
    Jpeg2000Cblk *b = j2kp_segment_block(block);
    uint8_t *data = av_realloc(b->data, size);
    if (data) {
        b->data = data;
        b->data_allocated = size;
    }
    *available = b->data_allocated;
    return true;
}

bool ff_j2kp_save_length(uint64_t block, uint64_t index, uint64_t value)
{
    j2kp_segment_block(block)->lengthinc[index] = value;
    return true;
}

bool ff_j2kp_save_header(uint64_t block, uint64_t passes, uint64_t lblock,
                         uint64_t modes, uint64_t placeholder, uint64_t terms,
                         uint64_t count, uint64_t cleanup, uint64_t refinement)
{
    Jpeg2000Cblk *b = j2kp_segment_block(block);
    b->npasses = passes;
    b->lblock = lblock;
    b->modes = modes;
    b->ht_plhd = placeholder;
    b->nb_terminationsinc = terms;
    b->nb_lengthinc = count;
    b->pass_lengths[0] = cleanup;
    b->pass_lengths[1] = refinement;
    return true;
}

bool ff_j2kp_segment_diagnostic(uint64_t stream, uint64_t code, uint64_t a, uint64_t b,
                                uint64_t c, uint64_t *status)
{
    AVCodecContext *avctx = j2kp_segment_stream(stream)->avctx;
    *status = 0;
    switch (code) {
    case 0:
        av_log(avctx, AV_LOG_WARNING, "Length information for a HT-codeblock is invalid\n");
        break;
    case 1:
        av_log(avctx, AV_LOG_WARNING, "Corrupted packet header is found.\n");
        break;
    case 2:
        avpriv_request_sample(avctx, "Too many passes");
        *status = (uint32_t)AVERROR_PATCHWELCOME;
        break;
    case 3:
        avpriv_request_sample(avctx, "Block with length beyond 16 bits");
        *status = (uint32_t)AVERROR_PATCHWELCOME;
        break;
    case 4:
        avpriv_request_sample(avctx, "Block with lengthinc greater than %zu", (size_t)a);
        *status = (uint32_t)AVERROR_PATCHWELCOME;
        break;
    case 5:
        av_log(avctx, AV_LOG_ERROR, "Block length %"PRIu16" or lengthinc %d is too large, left %d\n",
               (uint16_t)a, (int)b, (int)c);
        *status = (uint32_t)AVERROR_INVALIDDATA;
        break;
    }
    return true;
}

bool ff_j2kp_copy_packet_data(uint64_t stream, uint64_t block, uint64_t at, uint64_t length)
{
    bytestream2_get_bufferu(&j2kp_segment_stream(stream)->g, j2kp_segment_block(block)->data + at, length);
    return true;
}

bool ff_j2kp_pad_data(uint64_t block, uint64_t at)
{
    memset(j2kp_segment_block(block)->data + at, 0, 4);
    return true;
}

bool ff_j2kp_terminate_data(uint64_t block, uint64_t first, uint64_t second,
                            uint64_t index, uint64_t next)
{
    Jpeg2000Cblk *b = j2kp_segment_block(block);
    b->data[first] = 0xff;
    b->data[second] = 0xff;
    b->data_start[index] = next;
    return true;
}

bool ff_j2kp_save_payload(uint64_t block, uint64_t length, uint64_t terms, uint64_t pending)
{
    Jpeg2000Cblk *b = j2kp_segment_block(block);
    b->length = length;
    b->nb_terminations = terms;
    b->nb_terminationsinc = pending;
    return true;
}

static int j2kp_segments(Jpeg2000DecoderContext *s, Jpeg2000Cblk *b, const Jpeg2000CodingStyle *style)
{
    uint64_t status;
    av_assert0(vive_j2kp_segments((uintptr_t)s, (uintptr_t)b, style->cblk_style, b->npasses,
                                  b->lblock, b->modes, b->ht_plhd, b->nb_terminations,
                                  (uint32_t)b->pass_lengths[0], (uint32_t)b->pass_lengths[1],
                                  b->data_allocated, &status));
    return (int32_t)status;
}

static int j2kp_payload(Jpeg2000DecoderContext *s, Jpeg2000Cblk *b)
{
    uint64_t status;
    av_assert0(vive_j2kp_payload((uintptr_t)s, (uintptr_t)b, (uint8_t *)b->lengthinc,
                                 sizeof(*b->lengthinc) * b->nb_lengthinc, b->nb_lengthinc,
                                 b->lengthinc != NULL, b->data_allocated, b->length,
                                 b->nb_terminations, b->nb_terminationsinc,
                                 bytestream2_get_bytes_left(&s->g), HAVE_BIGENDIAN, &status));
    if (!status) {
        av_freep(&b->lengthinc);
        b->nb_lengthinc = 0;
    }
    return (int32_t)status;
}
