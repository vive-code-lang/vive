/* SPDX-License-Identifier: LGPL-2.1-or-later */

typedef struct ViveYuvBounds {
    VivePlaneSpan source[4], target[3];
    int sources, targets, target_step;
} ViveYuvBounds;

static size_t ff_vive_yuv_available(VivePlaneSpan span, ptrdiff_t offset)
{
    if (offset < span.low || (size_t)(offset - span.low) >= span.len)
        return 0;
    return span.len - (size_t)(offset - span.low);
}

/* A native sixteen-pixel store can cross the final writable byte. Later
 * source loads may alias that spill. Remember its bytes without extending
 * the caller's destination. One vector reaches at most 64 bytes per plane. */
typedef struct ViveYuvEdge {
    uintptr_t first, end;
    uint64_t present;
    uint8_t data[64];
} ViveYuvEdge;

static void ff_vive_yuv_load_edge(uint8_t *out, const uint8_t *in, size_t count,
                                  const ViveYuvEdge edges[], int planes)
{
    memcpy(out, in, count);
    for (int p = 0; p < planes; ++p) {
        const ViveYuvEdge *edge = &edges[p];
        if (!edge->present) continue;
        for (size_t i = 0; i < count; ++i) {
            uintptr_t offset = (uintptr_t)(in + i) - edge->end;
            if (offset < sizeof(edge->data) && (edge->present >> offset & 1))
                out[i] = edge->data[offset];
        }
    }
}

static int ff_vive_yuv_store_edge(ViveYuvEdge edges[], int planes, uintptr_t at, uint8_t value)
{
    for (int p = 0; p < planes; ++p) {
        if (at >= edges[p].first && at < edges[p].end) {
            *(uint8_t *)at = value;
            return 0;
        }
    }
    for (int p = 0; p < planes; ++p) {
        uintptr_t offset = at - edges[p].end;
        if (offset < sizeof(edges[p].data)) {
            edges[p].data[offset] = value;
            edges[p].present |= UINT64_C(1) << offset;
            return 1;
        }
    }
    return 0;
}

static int ff_vive_yuv_bounded_rows(SwsInternal *c, const uint8_t *const src[],
                                    const int ss[], int slice_y, uint8_t *const dst[],
                                    const int ds[], ViveYuvRegion region, const ViveYuvBounds *bounds)
{
    const int w = region.width;
    const int sub = c->opts.src_format == AV_PIX_FMT_YUV422P;
    const int step = bounds->target_step;
    ViveYuvEdge edges[3] = {0};
    int spilled = 0;
    for (int p = 0; p < bounds->targets; ++p) {
        uintptr_t origin = (uintptr_t)(dst[p] + (ptrdiff_t)slice_y * ds[p]);
        edges[p].first = origin + bounds->target[p].low;
        edges[p].end = edges[p].first + bounds->target[p].len;
    }
    for (int j = 0; j < region.height; ++j) {
        const uint8_t *in[4] = {0};
        uint8_t *out[4] = {0};
        size_t read[4], write[3];
        int complete = 1;
        for (int p = 0; p < bounds->sources; ++p) {
            int chroma = p == 1 || p == 2;
            ptrdiff_t row = (ptrdiff_t)(chroma && !sub ? j / 2 : j) * ss[p];
            in[p] = src[p] + row;
            read[p] = ff_vive_yuv_available(bounds->source[p], row);
            complete &= read[p] >= (size_t)(w >> chroma);
        }
        for (int p = 0; p < bounds->targets; ++p) {
            ptrdiff_t row = (ptrdiff_t)j * ds[p];
            out[p] = dst[p] + (ptrdiff_t)slice_y * ds[p] + row;
            write[p] = ff_vive_yuv_available(bounds->target[p], row);
            complete &= write[p] >= (size_t)w * step;
        }
        int x = spilled ? 0 : complete ? w : w - 16;
        ViveYuvRegion one = {x, 1, 1, j};
        if (x && !ff_vive_yuv_region(c, in, ss, 0, out, ds, 3, one)) return 0;
        one.width = 16;
        for (; x < w; x += 16) {
            uint8_t input[4][16] = {{0}}, output[3][64];
            const uint8_t *tile_in[4] = {0};
            uint8_t *tile_out[4] = {output[0], output[1], output[2], NULL};
            int pixels = 16;
            for (int p = 0; p < bounds->sources; ++p) {
                int chroma = p == 1 || p == 2;
                size_t base = x >> chroma;
                size_t n = read[p] > base ? FFMIN(read[p] - base, (size_t)(16 >> chroma)) : 0;
                if (n) ff_vive_yuv_load_edge(input[p], in[p] + base, n, edges, bounds->targets);
                tile_in[p] = input[p];
                pixels = FFMIN(pixels, (int)n << chroma);
            }
            if (!ff_vive_yuv_region(c, tile_in, ss, 0, tile_out, ds, 3, one)) return 0;
            for (int p = 0; p < bounds->targets; ++p) {
                size_t base = (size_t)x * step, count = (size_t)pixels * step;
                size_t n = write[p] > base ? FFMIN(write[p] - base, count) : 0;
                if (n) memcpy(out[p] + base, output[p], n);
                for (size_t i = n; i < count; ++i)
                    spilled |= ff_vive_yuv_store_edge(edges, bounds->targets,
                                                       (uintptr_t)out[p] + base + i, output[p][i]);
            }
        }
    }
    return 1;
}

int ff_vive_yuv_rgb(SwsInternal *c, const uint8_t *const src[], const int ss[],
                    int slice_y, int rows, uint8_t *const dst[], const int ds[], int kind)
{
    const int w = c->opts.dst_w;
    const int gbr = c->opts.dst_format == AV_PIX_FMT_GBRP;
    const int depth = ff_vive_dither_depth(c);
    const int mono = depth == 1;
    const int sub = c->opts.src_format == AV_PIX_FMT_YUV422P;
    const int layout = ff_vive_rgb_layout(c);
    const int bpp = gbr ? 1 : depth ? 2 : layout < 2 ? 3 : layout < 8 ? 4 : 6;
    ViveYuvRegion r = {0};
    /* The SSSE3 GBR selector uses the packed 24-bit pitch test before it
     * writes sixteen one-byte components into each separate plane. */
    if (!vive_sws_yuv_slice_layout(kind, w, rows, ds[0], gbr ? 3 : bpp, sub,
                                   &r.width, &r.height, &r.chroma))
        return 0;
    if ((!r.width && !mono) || !r.height) return 1;
    if (r.height == rows && r.width <= w && !(mono && (w & 1)))
        return ff_vive_yuv_region(c, src, ss, slice_y, dst, ds, kind, r);

    const int alpha = CONFIG_SWSCALE_ALPHA && c->opts.src_format == AV_PIX_FMT_YUVA420P && bpp == 4;
    ViveYuvBounds b = {.sources = mono ? 1 : alpha ? 4 : 3, .targets = gbr ? 3 : 1, .target_step = bpp};
    int complete = 1;
    for (int p = 0; p < b.sources; ++p) {
        int chroma = p == 1 || p == 2;
        int declared_rows = chroma && !sub ? (rows + 1) / 2 : rows;
        int wanted_rows = chroma ? r.chroma : r.height;
        size_t declared_w = (w + chroma) >> chroma;
        size_t wanted_w = mono ? (w + 1) & ~1 : r.width >> chroma;
        VivePlaneSpan declared = vive_plane_span(declared_rows, ss[p], declared_w);
        declared.len += 16; /* libavutil/frame.h documents this input read allowance. */
        VivePlaneSpan wanted = vive_plane_span(wanted_rows, ss[p], wanted_w);
        b.source[p] = vive_frame_plane_span(ff_vive_sws_frame(c, 0), p, src[p], declared, wanted);
        complete &= ff_vive_yuv_available(b.source[p], wanted.low) >= wanted.len;
    }
    for (int p = 0; p < b.targets; ++p) {
        const size_t active = av_image_get_linesize(c->opts.dst_format, w, p);
        const size_t row_bytes = kind == 3 ? r.width * bpp : av_image_get_linesize(c->opts.dst_format, mono ? w : r.width, p);
        uint8_t *origin = dst[p] + (ptrdiff_t)slice_y * ds[p];
        VivePlaneSpan declared = vive_plane_span(c->opts.dst_h, ds[p], active);
        declared.low -= (ptrdiff_t)slice_y * ds[p];
        VivePlaneSpan wanted = vive_plane_span(r.height, ds[p], row_bytes);
        b.target[p] = vive_frame_plane_span(ff_vive_sws_frame(c, 1), p, origin, declared, wanted);
        complete &= ff_vive_yuv_available(b.target[p], wanted.low) >= wanted.len;
    }
    if (complete) return ff_vive_yuv_region(c, src, ss, slice_y, dst, ds, kind, r);
    if (kind == 3)
        return ff_vive_yuv_bounded_rows(c, src, ss, slice_y, dst, ds, r, &b);
    /* The table writer visits pairs of rows. Its neighbour is optional for
     * a final odd slice and cannot be inferred from a raw pitch. */
    r.height = rows;
    r.chroma = sub ? rows : (rows + 1) / 2;
    return ff_vive_yuv_region(c, src, ss, slice_y, dst, ds, kind, r);
}
