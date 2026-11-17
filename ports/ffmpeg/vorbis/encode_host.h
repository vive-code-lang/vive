/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Native Vorbis encoder, copyright 2006 Oded Shimon. */
#include <vorbis_checked.h>
#include "libavutil/intfloat.h"

bool vbe_capacity(uint64_t writer, uint64_t *left)
{
    *left = (int64_t)put_bits_left((PutBitContext *)(uintptr_t)writer);
    return true;
}

bool vbe_put(uint64_t writer, uint64_t width, uint64_t value)
{
    put_bits((PutBitContext *)(uintptr_t)writer, width, value);
    return true;
}

bool vbe_symbol(uint64_t raw, uint64_t entry, uint64_t *width, uint64_t *value)
{
    const vorbis_enc_codebook *book = (void *)(uintptr_t)raw;
    *width = book->lens[entry];
    *value = book->codewords[entry];
    return true;
}

static inline int put_codeword(PutBitContext *pb, vorbis_enc_codebook *book, int entry)
{
    uint64_t ok;
    return vive_vorbis_write_codeword((uintptr_t)pb, (uintptr_t)book, entry, &ok) && ok ? 0 : AVERROR(EINVAL);
}

bool vbe_book(uint64_t ctx, uint64_t index, uint64_t *result)
{
    const vorbis_enc_context *venc = (void *)(uintptr_t)ctx;
    *result = (uintptr_t)&venc->codebooks[index];
    return true;
}

bool vbe_floor_class(uint64_t raw, uint64_t partition, uint64_t *result,
                     uint64_t *dim, uint64_t *shift, uint64_t *master)
{
    const vorbis_enc_floor *floor = (void *)(uintptr_t)raw;
    const vorbis_enc_floor_class *c = &floor->classes[floor->partition_to_class[partition]];
    *result = (uintptr_t)c;
    *dim = c->dim;
    *shift = c->subclass;
    *master = c->masterbook;
    return true;
}

bool vbe_subclass(uint64_t ctx, uint64_t raw, uint64_t index, uint64_t *result, uint64_t *entries)
{
    const vorbis_enc_context *venc = (void *)(uintptr_t)ctx;
    const vorbis_enc_floor_class *c = (void *)(uintptr_t)raw;
    const int id = c->books[index];
    const vorbis_enc_codebook *book = id < 0 ? NULL : &venc->codebooks[id];
    *result = (uintptr_t)book;
    *entries = book ? book->nentries : 1;
    return true;
}

static void floor_fit(vorbis_enc_context *venc, vorbis_enc_floor *fc, float *coeffs,
                      uint16_t *posts, int samples)
{
    float averages[MAX_FLOOR_VALUES];
    av_assert0(vive_vorbis_floor_fit(VORBIS_READ(coeffs, samples), VORBIS_READ(fc->list, fc->values),
                                     VORBIS_READ(ff_vorbis_floor1_inverse_db_table, 256),
                                     VORBIS_WRITE(averages, fc->values), VORBIS_WRITE(posts, fc->values),
                                     fc->values, av_float2int(venc->quality), fc->multiplier, HAVE_BIGENDIAN));
}

static int floor_encode(vorbis_enc_context *venc, vorbis_enc_floor *fc, PutBitContext *pb,
                        uint16_t *posts, float *floor, int samples)
{
    int coded[MAX_FLOOR_VALUES];
    unsigned range = 255 / fc->multiplier + 1;
    uint64_t ok;
    if (!vive_vorbis_floor_pack(VORBIS_READ(fc->list, fc->values), VORBIS_READ(posts, fc->values),
                                VORBIS_WRITE(coded, fc->values), fc->values, range, HAVE_BIGENDIAN) ||
        !vive_vorbis_floor_bits((uintptr_t)venc, (uintptr_t)fc, (uintptr_t)pb,
                                VORBIS_READ(posts, fc->values), VORBIS_READ(coded, fc->values),
                                fc->partitions, range, HAVE_BIGENDIAN, &ok) || !ok)
        return AVERROR(EINVAL);
    ff_vorbis_floor1_render_list(fc->list, fc->values, posts, coded, fc->multiplier, floor, samples);
    return 0;
}

bool vbe_dimensions(uint64_t ctx, uint64_t index, uint64_t *dim)
{
    const vorbis_enc_context *venc = (void *)(uintptr_t)ctx;
    *dim = venc->codebooks[index].ndimensions;
    return true;
}

bool vbe_choose(uint64_t ctx, uint64_t index, uint64_t raw, uint64_t start,
                uint64_t samples, uint64_t channels, uint64_t *entry)
{
    const vorbis_enc_context *venc = (void *)(uintptr_t)ctx;
    const vorbis_enc_codebook *cb = &venc->codebooks[index];
    const float *coeffs = (void *)(uintptr_t)raw;
    float vector[MAX_CODEBOOK_DIM];
    return vive_vorbis_collect(VORBIS_READ(coeffs, samples * channels), VORBIS_WRITE(vector, cb->ndimensions),
                               start, cb->ndimensions, samples, channels, HAVE_BIGENDIAN) &&
           vive_vorbis_nearest(VORBIS_READ(cb->lens, cb->nentries), VORBIS_READ(cb->pow2, cb->nentries),
                               VORBIS_READ(cb->dimensions, cb->ndimensions * cb->nentries),
                               VORBIS_READ(vector, cb->ndimensions), cb->ndimensions, HAVE_BIGENDIAN, entry);
}

bool vbe_subtract(uint64_t ctx, uint64_t index, uint64_t entry, uint64_t raw,
                  uint64_t start, uint64_t samples, uint64_t channels)
{
    const vorbis_enc_context *venc = (void *)(uintptr_t)ctx;
    const vorbis_enc_codebook *cb = &venc->codebooks[index];
    float *coeffs = (void *)(uintptr_t)raw;
    return vive_vorbis_subtract(VORBIS_WRITE(coeffs, samples * channels),
                                VORBIS_READ(cb->dimensions + entry * cb->ndimensions, cb->ndimensions),
                                start, cb->ndimensions, samples, channels, HAVE_BIGENDIAN);
}

static int residue_encode(vorbis_enc_context *venc, vorbis_enc_residue *rc, PutBitContext *pb,
                          float *coeffs, int samples, int channels)
{
    uint8_t classes[NUM_RESIDUE_PARTITIONS];
    int n = (rc->end - rc->begin) / rc->partition_size;
    uint64_t ok;
    if (!vive_vorbis_residue_classes(VORBIS_READ(coeffs, samples * channels), VORBIS_READ(rc->maxes, rc->classifications),
                                     VORBIS_WRITE(classes, n), rc->begin, rc->partition_size, n,
                                     rc->classifications, samples, HAVE_BIGENDIAN) ||
        !vive_vorbis_residue_bits((uintptr_t)venc, (uintptr_t)pb, VORBIS_READ(classes, n),
                                  VORBIS_READ(rc->books, rc->classifications), (uintptr_t)coeffs, rc->begin, n,
                                  rc->partition_size, rc->classifications, rc->classbook, samples, channels, &ok) || !ok)
        return AVERROR(EINVAL);
    return 0;
}
