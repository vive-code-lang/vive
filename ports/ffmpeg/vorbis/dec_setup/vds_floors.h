/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Vorbis decoder floor configuration, adapted from FFmpeg by Denes Balatoni.
 */
static vorbis_context *vds_floor_context(uint64_t ctx)
{
    return (vorbis_context *)(uintptr_t)ctx;
}

bool ff_vds_floor_bank(uint64_t ctx, uint64_t count, uint64_t *ok)
{
    vorbis_context *vc = vds_floor_context(ctx);
    vc->floor_count = count;
    vc->floors = av_calloc(count, sizeof(*vc->floors));
    *ok = !!vc->floors;
    return true;
}

bool ff_vds_floor_type(uint64_t ctx, uint64_t index, uint64_t kind)
{
    vds_floor_context(ctx)->floors[index].floor_type = kind;
    return true;
}

bool ff_vds_floor_one(uint64_t ctx, uint64_t index, uint64_t *status)
{
    vorbis_context *vc = vds_floor_context(ctx);
    vorbis_floor *floor = &vc->floors[index];
    vorbis_floor1 *f = &floor->data.t1;
    floor->decode = vorbis_floor1_decode;
    return vive_vds_floor_one(ctx, index,
                             f->partition_class, sizeof(f->partition_class),
                             f->class_dimensions, sizeof(f->class_dimensions),
                             f->class_subclasses, sizeof(f->class_subclasses),
                             f->class_masterbook, sizeof(f->class_masterbook),
                             (uint8_t *)f->subclass_books, sizeof(f->subclass_books),
                             vc->codebook_count, vc->blocksize[1] / 2, HAVE_BIGENDIAN,
                             AVERROR_INVALIDDATA, AVERROR(ENOMEM), status);
}

bool ff_vds_post_list(uint64_t ctx, uint64_t index, uint64_t partitions,
                      uint64_t multiplier, uint64_t count, uint64_t *ok)
{
    vorbis_floor1 *f = &vds_floor_context(ctx)->floors[index].data.t1;
    f->partitions = partitions;
    f->multiplier = multiplier;
    f->x_list_dim = count;
    f->list = av_calloc(count, sizeof(*f->list));
    *ok = !!f->list;
    return true;
}

bool ff_vds_post_values(uint64_t ctx, uint64_t index, uint64_t width,
                        uint64_t maximum, uint64_t *status)
{
    vorbis_context *vc = vds_floor_context(ctx);
    vorbis_floor1 *f = &vc->floors[index].data.t1;
    if (!vive_vds_floor_posts(ctx, (uint8_t *)f->list, f->x_list_dim * sizeof(*f->list),
                             width, maximum, f->x_list_dim, sizeof(*f->list), HAVE_BIGENDIAN))
        return false;
    *status = ff_vorbis_ready_floor1_list(vc->avctx, f->list, f->x_list_dim);
    return true;
}

bool ff_vds_floor_zero(uint64_t ctx, uint64_t index, uint64_t *status)
{
    vorbis_context *vc = vds_floor_context(ctx);
    vc->floors[index].decode = vorbis_floor0_decode;
    return vive_vds_floor_zero(ctx, index, vc->codebook_count,
                              AVERROR_INVALIDDATA, AVERROR(ENOMEM), status);
}

bool ff_vds_lsp_header(uint64_t ctx, uint64_t index, uint64_t order, uint64_t rate,
                       uint64_t bark, uint64_t bits, uint64_t offset, uint64_t books,
                       uint64_t *ok)
{
    vorbis_floor0 *f = &vds_floor_context(ctx)->floors[index].data.t0;
    f->order = order;
    f->rate = rate;
    f->bark_map_size = bark;
    f->amplitude_bits = bits;
    f->amplitude_offset = offset;
    f->num_books = books;
    f->book_list = av_malloc(books);
    *ok = !!f->book_list;
    return true;
}

bool ff_vds_lsp_book(uint64_t ctx, uint64_t index, uint64_t entry, uint64_t book,
                     uint64_t *dimensions)
{
    vorbis_context *vc = vds_floor_context(ctx);
    vc->floors[index].data.t0.book_list[entry] = book;
    *dimensions = vc->codebooks[book].dimensions;
    return true;
}

bool ff_vds_lsp_map(uint64_t ctx, uint64_t index, uint64_t block, uint64_t *ok)
{
    vorbis_context *vc = vds_floor_context(ctx);
    vorbis_floor0 *f = &vc->floors[index].data.t0;
    unsigned n = vc->blocksize[block] / 2;
    size_t bytes = (n + 1) * sizeof(*f->map[block]);
    f->map[block] = av_malloc(bytes);
    *ok = !!f->map[block];
    if (!*ok)
        return true;
    f->map_size[block] = n;
    return vive_vds_floor_map((uint8_t *)f->map[block], bytes, f->rate, f->bark_map_size,
                             n, HAVE_BIGENDIAN);
}

bool ff_vds_lsp_allocate(uint64_t ctx, uint64_t index, uint64_t length, uint64_t *ok)
{
    vorbis_floor0 *f = &vds_floor_context(ctx)->floors[index].data.t0;
    f->lsp = av_malloc_array(length, sizeof(*f->lsp));
    *ok = !!f->lsp;
    return true;
}

static int vds_parse_floors(vorbis_context *vc)
{
    uint64_t status;
    return vive_vds_floors((uintptr_t)vc, AVERROR_INVALIDDATA, AVERROR(ENOMEM), &status)
         ? (int)status : AVERROR_INVALIDDATA;
}
