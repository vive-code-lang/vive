/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_cbs_io.h>

typedef struct FFViveCBSInput {
    CodedBitstreamContext *ctx;
    CodedBitstreamFragment *frag;
    CodedBitstreamUnit *unit;
    const AVBufferRef *buffer;
    const uint8_t *data;
    size_t size;
} FFViveCBSInput;

static FFViveCBSInput *cbs_io_input(uint64_t h)
{
    return (FFViveCBSInput *)(uintptr_t)h;
}

bool CBS_IO_BORROW_INPUT(uint64_t h)
{
    FFViveCBSInput *j = cbs_io_input(h);
    j->frag->data_ref = av_buffer_ref(j->buffer);
    if (!j->frag->data_ref)
        return false;
    j->frag->data = (uint8_t *)j->data;
    j->frag->data_size = j->size;
    return true;
}

bool CBS_IO_COPY_INPUT(uint64_t h, uint64_t total)
{
    FFViveCBSInput *j = cbs_io_input(h);
    av_assert0(!j->frag->data && !j->frag->data_ref);
    j->frag->data_ref = av_buffer_alloc(total);
    if (!j->frag->data_ref)
        return false;
    j->frag->data = j->frag->data_ref->data;
    j->frag->data_size = j->size;
    return VIVE_CBS_ROOT(io_copy_padded)(j->data, j->size, j->frag->data, total);
}

bool CBS_IO_SPLIT(uint64_t h, uint64_t header, uint64_t *status)
{
    FFViveCBSInput *j = cbs_io_input(h);
    *status = j->ctx->codec->split_fragment(j->ctx, j->frag, header);
    return true;
}

bool CBS_IO_NEXT_INPUT(uint64_t h, uint64_t i, uint64_t *exists, uint64_t *kind,
                       uint64_t *filtered, uint64_t *count)
{
    FFViveCBSInput *j = cbs_io_input(h);
    *exists = i < j->frag->nb_units;
    *kind = *filtered = *count = 0;
    if (*exists) {
        j->unit = &j->frag->units[i];
        *kind = j->unit->type;
        *filtered = j->ctx->decompose_unit_types != NULL;
        *count = FFMAX(0, j->ctx->nb_decompose_unit_types);
    }
    return true;
}

bool CBS_IO_SELECTION(uint64_t h, uint64_t i, uint64_t *kind)
{
    *kind = cbs_io_input(h)->ctx->decompose_unit_types[i];
    return true;
}

bool CBS_IO_RELEASE_CONTENT(uint64_t h)
{
    CodedBitstreamUnit *unit = cbs_io_input(h)->unit;
    av_refstruct_unref(&unit->content_ref);
    unit->content = NULL;
    return true;
}

bool CBS_IO_DECODE(uint64_t h, uint64_t *status)
{
    FFViveCBSInput *j = cbs_io_input(h);
    av_assert0(j->unit->data && j->unit->data_ref);
    *status = j->ctx->codec->read_unit(j->ctx, j->unit);
    return true;
}

bool CBS_IO_UNIMPLEMENTED(uint64_t h, uint64_t i)
{
    FFViveCBSInput *j = cbs_io_input(h);
    av_log(j->ctx->log_ctx, AV_LOG_VERBOSE,
           "Decomposition unimplemented for unit %d (type %"PRIu32").\n", (int)i, j->unit->type);
    return true;
}

bool CBS_IO_SKIPPED(uint64_t h, uint64_t i)
{
    FFViveCBSInput *j = cbs_io_input(h);
    av_log(j->ctx->log_ctx, AV_LOG_VERBOSE,
           "Skipping decomposition of unit %d (type %"PRIu32").\n", (int)i, j->unit->type);
    return true;
}

bool CBS_IO_READ_ERROR(uint64_t h, uint64_t i, uint64_t status)
{
    FFViveCBSInput *j = cbs_io_input(h);
    av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Failed to read unit %d (type %"PRIu32"): %s.\n",
           (int)i, j->unit->type, av_err2str((int)(int64_t)status));
    return true;
}

static int cbs_read_data(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag,
                         const AVBufferRef *buf, const uint8_t *data, size_t size, int header)
{
    FFViveCBSInput j = { .ctx = ctx, .frag = frag, .buffer = buf, .data = data, .size = size };
    uint64_t status;
    if (!VIVE_CBS_ROOT(io_read)((uintptr_t)&j, buf != NULL, size, AV_INPUT_BUFFER_PADDING_SIZE,
                                header, AVERROR(ENOMEM), AVERROR(ENOSYS), AVERROR(EAGAIN), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
