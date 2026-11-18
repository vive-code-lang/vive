/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg Vorbis I decoder by Denes Balatoni. */
#include "vorbis_checked.h"
#include "vorbis_dec_residue_abi.h"

typedef struct VDRJob {
    vorbis_context *vc;
    float *output;
    size_t output_bytes;
    unsigned kind;
    unsigned channels;
    unsigned samples;
} VDRJob;

bool vdr_read_symbol(uint64_t handle, uint64_t index, uint64_t *symbol)
{
    VDRJob *j = (void *)(uintptr_t)handle;
    vorbis_codebook *book = &j->vc->codebooks[index];
    *symbol = (int64_t)get_vlc2(&j->vc->gb, book->vlc.table, book->nb_bits, 3);
    return true;
}

bool vdr_vector_dimension(uint64_t handle, uint64_t index, uint64_t *dimensions)
{
    VDRJob *j = (void *)(uintptr_t)handle;
    vorbis_codebook *book = &j->vc->codebooks[index];
    *dimensions = book->codevectors ? book->dimensions : 0;
    return true;
}

bool vdr_bits_left(uint64_t handle, uint64_t *remaining)
{
    VDRJob *j = (void *)(uintptr_t)handle;
    *remaining = (int64_t)get_bits_left(&j->vc->gb);
    return true;
}

bool vdr_add_vector(uint64_t handle, uint64_t index, uint64_t symbol,
                    uint64_t ch, uint64_t offset, uint64_t vector, uint64_t step)
{
    VDRJob *j = (void *)(uintptr_t)handle;
    vorbis_codebook *book = &j->vc->codebooks[index];
    const float *code = book->codevectors + symbol * book->dimensions;
    return vive_vorbis_accumulate((uint8_t *)j->output, j->output_bytes,
                                   (const uint8_t *)code, book->dimensions * sizeof(*code),
                                   j->kind, ch, j->channels, j->samples,
                                   offset, vector, step, book->dimensions, HAVE_BIGENDIAN);
}

bool vdr_report(uint64_t handle, uint64_t reason, uint64_t value)
{
    VDRJob *j = (void *)(uintptr_t)handle;
    switch (reason) {
    case 0: av_log(j->vc->avctx, AV_LOG_ERROR, " Invalid residue type while residue decode?! \n"); break;
    case 1: av_log(j->vc->avctx, AV_LOG_ERROR, "Invalid vlc code decoding %d channel.", (int)value); break;
    case 2: av_log(j->vc->avctx, AV_LOG_ERROR, "Insufficient output buffer\n"); break;
    case 3: av_log(j->vc->avctx, AV_LOG_ERROR, "Overread %d bits\n", (int)value); break;
    }
    return true;
}

static int vorbis_residue_decode(vorbis_context *vc, vorbis_residue *vr, unsigned ch,
                                 uint8_t *do_not_decode, float *vec,
                                 unsigned vlen, unsigned ch_left)
{
    VDRJob job = { vc, vec, (size_t)ch_left * vlen * sizeof(*vec), vr->type, ch, vlen };
    uint64_t status;
    bool ok = vive_vdr_decode((uintptr_t)&job, do_not_decode, ch, vr->classifs,
                              (size_t)vr->ptns_to_read * ch, (const uint8_t *)vr->books, sizeof(vr->books),
                              vr->type, ch, vlen, ch_left, vr->begin, vr->end, vr->partition_size,
                              vr->ptns_to_read, vr->classbook, vc->codebooks[vr->classbook].dimensions,
                              vr->classifications, vr->maxpass, HAVE_BIGENDIAN, (int64_t)AVERROR_INVALIDDATA,
                              &status);
    return ok ? (int64_t)status : AVERROR_INVALIDDATA;
}
