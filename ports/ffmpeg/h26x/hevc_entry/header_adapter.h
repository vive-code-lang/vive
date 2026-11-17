/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_entry.h>
#include <h26x_bit_context.h>

typedef struct FFViveEntryHeader {
    SliceHeader *sh;
    const HEVCContext *s;
} FFViveEntryHeader;

static inline FFViveEntryHeader *entry_header(uint64_t word)
{
    return (FFViveEntryHeader *)(uintptr_t)word;
}

bool ff_vive_hentries_count(uint64_t job, uint64_t n)
{
    entry_header(job)->sh->num_entry_point_offsets = n;
    return true;
}

bool ff_vive_hentries_reserve(uint64_t job, uint64_t n, uint64_t *allocated)
{
    SliceHeader *sh = entry_header(job)->sh;
    av_freep(&sh->entry_point_offset);
    av_freep(&sh->offset);
    av_freep(&sh->size);
    sh->entry_point_offset = av_malloc_array(n, sizeof(*sh->entry_point_offset));
    sh->offset = av_malloc_array(n + 1, sizeof(*sh->offset));
    sh->size = av_malloc_array(n + 1, sizeof(*sh->size));
    *allocated = sh->entry_point_offset && sh->offset && sh->size;
    return true;
}

bool ff_vive_hentries_store(uint64_t job, uint64_t index, uint64_t value)
{
    entry_header(job)->sh->entry_point_offset[index] = value;
    return true;
}

bool ff_vive_hentries_error(uint64_t job, uint64_t reason, uint64_t value, uint64_t *status)
{
    AVCodecContext *avctx = entry_header(job)->s->avctx;
    if (reason == 0)
        av_log(avctx, AV_LOG_ERROR, "num_entry_point_offsets %d is invalid\n", (int32_t)value);
    else if (reason == 1)
        av_log(avctx, AV_LOG_ERROR, "offset_len %d is invalid\n", (int32_t)value);
    else
        av_log(avctx, AV_LOG_ERROR, "Failed to allocate memory\n");
    *status = (uint32_t)(reason == 2 ? AVERROR(ENOMEM) : AVERROR_INVALIDDATA);
    return true;
}

static int hevc_entry_header(SliceHeader *sh, const HEVCContext *s, GetBitContext *gb, int enabled)
{
    FFViveEntryHeader job = { sh, s };
    FFViveH26xBits bits = ff_vive_h26x_bits(gb);
    uint64_t next, status;
    if (!vive_hevc_entry_header(bits.data, bits.bytes, (uintptr_t)&job, bits.pos, bits.end,
                                bits.limit, enabled, &next, &status))
        return AVERROR_INVALIDDATA;
    ff_vive_h26x_at(gb, next);
    return (int32_t)status;
}
