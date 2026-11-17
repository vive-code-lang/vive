/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_cbs_io.h>

typedef struct FFViveCBSOutput {
    CodedBitstreamContext *ctx;
    CodedBitstreamFragment *frag;
    CodedBitstreamUnit *unit;
    AVCodecParameters *par;
    AVPacket *packet;
    PutBitContext bits;
} FFViveCBSOutput;

static FFViveCBSOutput *cbs_io_output(uint64_t h)
{
    return (FFViveCBSOutput *)(uintptr_t)h;
}

bool CBS_IO_NEXT_OUTPUT(uint64_t h, uint64_t i, uint64_t *exists, uint64_t *present)
{
    FFViveCBSOutput *j = cbs_io_output(h);
    *exists = i < j->frag->nb_units;
    *present = 0;
    if (*exists) {
        j->unit = &j->frag->units[i];
        *present = j->unit->content != NULL;
    }
    return true;
}

bool CBS_IO_RELEASE_UNIT_DATA(uint64_t h)
{
    CodedBitstreamUnit *u = cbs_io_output(h)->unit;
    av_buffer_unref(&u->data_ref);
    u->data = NULL;
    return true;
}

bool CBS_IO_WRITER(uint64_t h, uint64_t *ready, uint64_t *capacity)
{
    CodedBitstreamContext *ctx = cbs_io_output(h)->ctx;
    *ready = ctx->write_buffer != NULL;
    *capacity = ctx->write_buffer_size;
    return true;
}

bool CBS_IO_RESERVE(uint64_t h, uint64_t capacity, uint64_t *status)
{
    CodedBitstreamContext *ctx = cbs_io_output(h)->ctx;
    int error;
    ctx->write_buffer_size = capacity;
    error = av_reallocp(&ctx->write_buffer, capacity);
    if (error < 0)
        av_log(ctx->log_ctx, AV_LOG_ERROR, "Unable to allocate a sufficiently large write buffer "
               "(last attempt %zu bytes).\n", ctx->write_buffer_size);
    *status = error;
    return true;
}

bool CBS_IO_ENCODE(uint64_t h, uint64_t *status)
{
    FFViveCBSOutput *j = cbs_io_output(h);
    init_put_bits(&j->bits, j->ctx->write_buffer, j->ctx->write_buffer_size);
    *status = j->ctx->codec->write_unit(j->ctx, j->unit, &j->bits);
    return true;
}

bool CBS_IO_BIT_COUNT(uint64_t h, uint64_t *count)
{
    FFViveCBSOutput *j = cbs_io_output(h);
    *count = put_bits_count(&j->bits);
    av_assert0(*count <= 8 * j->ctx->write_buffer_size);
    return true;
}

bool CBS_IO_FLUSH_BITS(uint64_t h, uint64_t padding, uint64_t *size)
{
    FFViveCBSOutput *j = cbs_io_output(h);
    j->unit->data_bit_padding = padding;
    flush_put_bits(&j->bits);
    *size = put_bytes_output(&j->bits);
    return true;
}

bool CBS_IO_SAVE_UNIT(uint64_t h, uint64_t size, uint64_t total)
{
    FFViveCBSOutput *j = cbs_io_output(h);
    CodedBitstreamUnit *u = j->unit;
    av_assert0(!u->data && !u->data_ref);
    u->data_ref = av_buffer_alloc(total);
    if (!u->data_ref)
        return false;
    u->data = u->data_ref->data;
    u->data_size = size;
    return VIVE_CBS_ROOT(io_copy_padded)(j->ctx->write_buffer, size, u->data, total);
}

bool CBS_IO_WRITE_ERROR(uint64_t h, uint64_t i)
{
    FFViveCBSOutput *j = cbs_io_output(h);
    av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Failed to write unit %d (type %"PRIu32").\n",
           (int)i, j->unit->type);
    return true;
}

bool CBS_IO_RELEASE_FRAGMENT(uint64_t h)
{
    CodedBitstreamFragment *frag = cbs_io_output(h)->frag;
    av_buffer_unref(&frag->data_ref);
    frag->data = NULL;
    return true;
}

bool CBS_IO_ASSEMBLE(uint64_t h, uint64_t *status, uint64_t *size)
{
    FFViveCBSOutput *j = cbs_io_output(h);
    int error = j->ctx->codec->assemble_fragment(j->ctx, j->frag);
    if (error < 0)
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Failed to assemble fragment.\n");
    else
        av_assert0(j->frag->data && j->frag->data_ref);
    *status = error;
    *size = j->frag->data_size;
    return true;
}

bool CBS_IO_CLEAR_EXTRA(uint64_t h)
{
    AVCodecParameters *par = cbs_io_output(h)->par;
    av_freep(&par->extradata);
    par->extradata_size = 0;
    return true;
}

bool CBS_IO_SAVE_EXTRA(uint64_t h, uint64_t size, uint64_t total)
{
    FFViveCBSOutput *j = cbs_io_output(h);
    j->par->extradata = av_malloc(total);
    if (!j->par->extradata)
        return false;
    if (!VIVE_CBS_ROOT(io_copy_padded)(j->frag->data, size, j->par->extradata, total))
        return false;
    j->par->extradata_size = size;
    return true;
}

bool CBS_IO_PUBLISH_PACKET(uint64_t h)
{
    FFViveCBSOutput *j = cbs_io_output(h);
    AVPacket *pkt = j->packet;
    AVBufferRef *buf = av_buffer_ref(j->frag->data_ref);
    if (!buf)
        return false;
    av_buffer_unref(&pkt->buf);
    pkt->buf = buf;
    pkt->data = j->frag->data;
    pkt->size = j->frag->data_size;
    return true;
}

static int cbs_io_write(FFViveCBSOutput *j, unsigned destination)
{
    uint64_t status;
    if (!VIVE_CBS_ROOT(io_write)((uintptr_t)j, destination, AV_INPUT_BUFFER_PADDING_SIZE, INT_MAX / 8,
                                 AVERROR(ENOMEM), AVERROR(ENOSPC), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

int CBS_FUNC(write_fragment_data)(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag)
{
    FFViveCBSOutput j = { .ctx = ctx, .frag = frag };
    return cbs_io_write(&j, 0);
}

int CBS_FUNC(write_extradata)(CodedBitstreamContext *ctx, AVCodecParameters *par, CodedBitstreamFragment *frag)
{
    FFViveCBSOutput j = { .ctx = ctx, .frag = frag, .par = par };
    return cbs_io_write(&j, 1);
}

int CBS_FUNC(write_packet)(CodedBitstreamContext *ctx, AVPacket *pkt, CodedBitstreamFragment *frag)
{
    FFViveCBSOutput j = { .ctx = ctx, .frag = frag, .packet = pkt };
    return cbs_io_write(&j, 2);
}
