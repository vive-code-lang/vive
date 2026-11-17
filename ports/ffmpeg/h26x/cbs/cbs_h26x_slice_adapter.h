/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFViveCBSSlice {
    PutBitContext *pbc;
    const uint8_t *src;
} FFViveCBSSlice;

bool ff_vive_cbs_put(uint64_t writer, uint64_t width, uint64_t value)
{
    PutBitContext *pbc = ((FFViveCBSSlice *)(uintptr_t)writer)->pbc;
    if (width == 32)
        put_bits32(pbc, value);
    else
        put_bits(pbc, width, value);
    return true;
}

bool ff_vive_cbs_copy_aligned(uint64_t writer, uint64_t offset, uint64_t size)
{
    FFViveCBSSlice *w = (FFViveCBSSlice *)(uintptr_t)writer;
    flush_put_bits(w->pbc);
    memcpy(put_bits_ptr(w->pbc), w->src + offset, size);
    skip_put_bytes(w->pbc, size);
    return true;
}

bool ff_vive_cbs_missing_stop(uint64_t writer)
{
    av_assert0(0 && "missing rbsp_stop_one_bit");
    return false;
}

int ff_cbs_h2645_write_slice_data(CodedBitstreamContext *ctx, PutBitContext *pbc,
                                  const uint8_t *data, size_t data_size, int data_bit_start)
{
    FFViveCBSSlice w = { pbc, data };
    uint64_t status;
    av_assert0(data_bit_start >= 0 && data_size > data_bit_start / 8);
    if (!vive_cbs_slice_data(data, data_size, (uintptr_t)&w, data_bit_start, put_bits_left(pbc),
                             put_bits_count(pbc) % 8, AVERROR(ENOSPC), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
