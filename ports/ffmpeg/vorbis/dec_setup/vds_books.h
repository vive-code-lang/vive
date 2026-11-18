/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Vorbis I decoder, adapted from FFmpeg by Denes Balatoni. */
typedef struct VdsBooks {
    vorbis_context *vc;
    uint8_t *lengths;
    uint32_t *codes;
    uint16_t *multiplicands;
} VdsBooks;

bool ff_vds_book_storage(uint64_t handle, uint64_t count, uint64_t *ok)
{
    VdsBooks *b = (void *)(uintptr_t)handle;
    b->vc->codebook_count = count;
    b->vc->codebooks = av_calloc(count, sizeof(*b->vc->codebooks));
    *ok = b->vc->codebooks && b->lengths && b->codes && b->multiplicands;
    return true;
}

bool ff_vds_book_format(uint64_t handle, uint64_t index, uint64_t dim, uint64_t lookup)
{
    VdsBooks *b = (void *)(uintptr_t)handle;
    vorbis_codebook *book = &b->vc->codebooks[index];
    book->dimensions = dim;
    book->lookup_type = lookup;
    return true;
}

bool ff_vds_book_vectors(uint64_t handle, uint64_t index, uint8_t *lengths, size_t lengths_size,
                         const uint8_t *quant, size_t quant_size, uint64_t entries,
                         uint64_t used, uint64_t dim, uint64_t radix,
                         uint64_t minimum, uint64_t delta, uint64_t sequence,
                         uint64_t *status)
{
    VdsBooks *b = (void *)(uintptr_t)handle;
    vorbis_codebook *book = &b->vc->codebooks[index];
    uint64_t valid;
    if (used) {
        book->codevectors = av_calloc(used, dim * sizeof(*book->codevectors));
        if (!book->codevectors) {
            *status = AVERROR(ENOMEM);
            return true;
        }
    }
    bool ok = vive_vds_expand_vectors(lengths, lengths_size, quant, quant_size,
                                      (uint8_t *)book->codevectors, used * dim * sizeof(*book->codevectors),
                                      entries, used, dim, radix, minimum, delta, sequence,
                                      HAVE_BIGENDIAN, &valid);
    *status = ok && valid ? 0 : AVERROR_INVALIDDATA;
    return true;
}

bool ff_vds_book_vlc(uint64_t handle, uint64_t index, const uint8_t *lengths,
                     size_t lengths_size, uint64_t entries, uint64_t width, uint64_t depth, uint64_t *status)
{
    VdsBooks *b = (void *)(uintptr_t)handle;
    vorbis_codebook *book = &b->vc->codebooks[index];
    int ret = ff_vorbis_len2vlc((uint8_t *)lengths, b->codes, entries);
    if (!ret) {
        book->nb_bits = width;
        book->maxdepth = depth;
        ret = vlc_init(&book->vlc, width, entries, lengths, sizeof(*lengths),
                       sizeof(*lengths), b->codes, sizeof(*b->codes), sizeof(*b->codes),
                       VLC_INIT_LE);
    }
    *status = ret;
    return true;
}

static int vds_parse_codebooks(vorbis_context *vc)
{
    VdsBooks b = {
        .vc = vc,
        .lengths = av_calloc(V_MAX_VLCS, sizeof(*b.lengths)),
        .codes = av_calloc(V_MAX_VLCS, sizeof(*b.codes)),
        .multiplicands = av_malloc_array(V_MAX_VLCS, sizeof(*b.multiplicands)),
    };
    uint64_t result;
    bool ok = vive_vds_books((uintptr_t)vc, (uintptr_t)&b,
                             b.lengths, b.lengths ? V_MAX_VLCS : 0,
                             (uint8_t *)b.multiplicands,
                             b.multiplicands ? V_MAX_VLCS * sizeof(*b.multiplicands) : 0,
                             AVERROR_INVALIDDATA, AVERROR(ENOMEM), HAVE_BIGENDIAN, &result);
    av_free(b.lengths);
    av_free(b.codes);
    av_free(b.multiplicands);
    return ok ? (int)result : AVERROR_INVALIDDATA;
}
