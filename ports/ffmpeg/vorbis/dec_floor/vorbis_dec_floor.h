/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Vorbis decoder floor callbacks, adapted from FFmpeg by Denes Balatoni. */
#include <vorbis_dec_floor_abi.h>
#include "libavutil/intfloat.h"

bool vdf_bits(uint64_t decoder, uint64_t width, uint64_t *value)
{
    vorbis_context *vc = (void *)(uintptr_t)decoder;
    *value = get_bits64(&vc->gb, width);
    return true;
}

bool vdf_symbol(uint64_t decoder, uint64_t book, uint64_t *value)
{
    vorbis_context *vc = (void *)(uintptr_t)decoder;
    const vorbis_codebook *cb = &vc->codebooks[book];
    *value = (int64_t)get_vlc2(&vc->gb, cb->vlc.table, cb->nb_bits, 3);
    return true;
}

bool vdf_dimensions(uint64_t decoder, uint64_t book, uint64_t *size)
{
    const vorbis_context *vc = (const void *)(uintptr_t)decoder;
    const vorbis_codebook *cb = &vc->codebooks[book];
    *size = cb->codevectors ? cb->dimensions : 0;
    return true;
}

bool vdf_component(uint64_t decoder, uint64_t book, uint64_t at, uint64_t *value)
{
    const vorbis_context *vc = (const void *)(uintptr_t)decoder;
    *value = av_float2int(vc->codebooks[book].codevectors[at]);
    return true;
}

bool vdf_bad_book(uint64_t decoder)
{
    const vorbis_context *vc = (const void *)(uintptr_t)decoder;
    av_log(vc->avctx, AV_LOG_ERROR, "floor0 dec: booknumber too high!\n");
    return true;
}

static int vorbis_floor0_decode(vorbis_context *vc, vorbis_floor_data *vfu, float *vec)
{
    vorbis_floor0 *vf = &vfu->t0;
    unsigned block = vc->modes[vc->mode_number].blockflag;
    size_t bins = vf->map_size[block];
    uint64_t status;
    if (!vive_vdf_floor0((uintptr_t)vc, vf->book_list, vf->num_books,
                         (uint8_t *)vf->lsp, vf->order * sizeof(float),
                         (const uint8_t *)vf->map[block], bins * sizeof(int32_t),
                         (uint8_t *)vec, bins * sizeof(float),
                         vf->order, vf->bark_map_size, vf->amplitude_bits,
                         vf->amplitude_offset, HAVE_BIGENDIAN, &status) || status == 2)
        return AVERROR_INVALIDDATA;
    return (int)status;
}

static int vorbis_floor1_decode(vorbis_context *vc, vorbis_floor_data *vfu, float *vec)
{
    const vorbis_floor1 *vf = &vfu->t1;
    uint16_t raw[258], levels[258];
    int flags[258];
    uint64_t status;
    if (!vive_vdf_floor1((uintptr_t)vc, vf->partition_class, vf->partitions,
                         vf->class_dimensions, sizeof(vf->class_dimensions),
                         vf->class_subclasses, sizeof(vf->class_subclasses),
                         vf->class_masterbook, sizeof(vf->class_masterbook),
                         (const uint8_t *)vf->subclass_books, sizeof(vf->subclass_books),
                         (const uint8_t *)vf->list, vf->x_list_dim * sizeof(*vf->list),
                         (uint8_t *)raw, sizeof(raw), (uint8_t *)levels, sizeof(levels),
                         (uint8_t *)flags, sizeof(flags),
                         vf->x_list_dim, vf->multiplier, HAVE_BIGENDIAN, &status) || status == 2)
        return AVERROR_INVALIDDATA;
    if (!status)
        ff_vorbis_floor1_render_list(vf->list, vf->x_list_dim, levels, flags,
                                     vf->multiplier, vec, vf->list[1].x);
    return (int)status;
}
