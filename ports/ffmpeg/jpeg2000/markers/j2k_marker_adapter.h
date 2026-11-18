/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 jpeg2000dec.c, Kamil Nowosad, Nicolas Bertrand and Caleb Etemesi.
 */
#include "vive_j2k_decoder.h"
#include "size_adapter.h"
#include "coding_adapter.h"

static Jpeg2000DecoderContext *decoder(uint64_t ctx)
{
    return (Jpeg2000DecoderContext *)(uintptr_t)ctx;
}

static Jpeg2000Tile *current_tile(uint64_t ctx)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    return s->curtileno < 0 ? NULL : &s->tile[s->curtileno];
}

/* POC entries are published as a group once all pass validation. */
bool ff_vive_j2km_poc_entry(uint64_t scratch, uint64_t i, uint64_t rs, uint64_t cs,
                            uint64_t layer, uint64_t re, uint64_t ce, uint64_t order)
{
    Jpeg2000POC *tmp = (Jpeg2000POC *)(uintptr_t)scratch;
    tmp->poc[i] = (Jpeg2000POCEntry){ .RSpoc = rs, .CSpoc = cs, .LYEpoc = layer,
                                       .REpoc = re, .CEpoc = ce, .Ppoc = order };
    return true;
}

bool ff_vive_j2km_bad_poc(uint64_t ctx, uint64_t i, uint64_t rs, uint64_t cs,
                          uint64_t layer, uint64_t re, uint64_t ce, uint64_t order)
{
    av_log(decoder(ctx)->avctx, AV_LOG_ERROR, "POC Entry %d is invalid (%d, %d, %d, %d, %d, %d)\n",
           (int)i, (int)rs, (int)cs, (int)layer, (int)re, (int)ce, (int)order);
    return true;
}

static int progression(Jpeg2000DecoderContext *s, int n, Jpeg2000POC *poc)
{
    Jpeg2000POC tmp = {0};
    uint64_t count, used, status, note;
    av_assert0(vive_j2km_poc((uintptr_t)s, (uintptr_t)&tmp, s->g.buffer, bytestream2_get_bytes_left(&s->g),
                             n, s->ncomponents, poc->nb_poc, poc->is_default, MAX_POCS,
                             AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, &status, &used, &count, &note));
    bytestream2_skipu(&s->g, used);
    if (note == 1) av_log(s->avctx, AV_LOG_ERROR, "Insufficient space for POC\n");
    if (note == 2) avpriv_request_sample(s->avctx, "Fat POC not supported");
    if (note == 3) avpriv_request_sample(s->avctx, "Too many POCs (%d)", (int)count);
    if (!status) {
        if (poc->is_default || !poc->nb_poc)
            *poc = tmp;
        else
            memcpy(poc->poc + poc->nb_poc, tmp.poc, count * sizeof(tmp.poc[0]));
        poc->nb_poc += count;
    }
    return status;
}

static int tile_start(Jpeg2000DecoderContext *s, int length)
{
    uint64_t used, status, tile, number, size, message;
    av_assert0(vive_j2km_sot(s->g.buffer, bytestream2_get_bytes_left(&s->g), length, s->numXtiles*s->numYtiles,
                             FF_ARRAY_ELEMS(s->tile[0].tile_part), AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME,
                             &status, &used, &tile, &number, &size, &message));
    bytestream2_skipu(&s->g, used);
    if (used)
        s->curtileno = tile;
    if (message == 1) av_log(s->avctx, AV_LOG_ERROR, "Psot %u too big\n", (unsigned)size);
    if (message == 2) avpriv_request_sample(s->avctx, "Too many tile parts");
    if (!status) {
        Jpeg2000Tile *t = &s->tile[tile];
        int64_t end = (int64_t)size + bytestream2_tell(&s->g) - length - 2;
        t->tp_idx = number;
        t->tile_part[number].tile_index = tile;
        t->tile_part[number].tp_end = s->g.buffer_start + FFMAX(0,end);
        if (!number) {
            memcpy(t->codsty, s->codsty, s->ncomponents * sizeof(*t->codsty));
            memcpy(t->qntsty, s->qntsty, s->ncomponents * sizeof(*t->qntsty));
            t->poc = s->poc;
            t->poc.is_default = 1;
        }
    }
    return status;
}

bool ff_vive_j2km_header_state(uint64_t ctx, uint64_t *components, uint64_t *allocated, uint64_t *has_tile,
                               uint64_t *ppm, uint64_t *ht, uint64_t *heterogeneous, uint64_t *roi)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    *components = s->ncomponents;
    *allocated = !!s->tile;
    *has_tile = s->curtileno >= 0;
    *ppm = s->has_ppm;
    *ht = s->isHT;
    *heterogeneous = s->Ccap15_b11;
    *roi = s->Ccap15_b12;
    return true;
}

bool ff_vive_j2km_error(uint64_t ctx, const uint8_t *fmt, size_t len, uint64_t a, uint64_t b)
{
    av_log(decoder(ctx)->avctx, AV_LOG_ERROR, (const char *)fmt, (unsigned)a, (unsigned)b);
    return true;
}

bool ff_vive_j2km_warning(uint64_t ctx, const uint8_t *text, size_t len)
{
    av_log(decoder(ctx)->avctx, AV_LOG_WARNING, "%s", (const char *)text);
    return true;
}

bool ff_vive_j2km_homogeneous(uint64_t ctx, uint64_t marker)
{
    static const char *const names[] = { [JPEG2000_COD&15]="COD", [JPEG2000_COC&15]="COC",
        [JPEG2000_QCD&15]="QCD", [JPEG2000_QCC&15]="QCC", [JPEG2000_RGN&15]="RGN", [JPEG2000_POC&15]="POC" };
    av_log(decoder(ctx)->avctx, AV_LOG_ERROR,
           "%s marker found in a tile header but the codestream belongs to the HOMOGENEOUS set\n", names[marker & 15]);
    return true;
}

/* These marker workers borrow the FFmpeg style arrays for the active tile. */
bool ff_vive_j2km_segment(uint64_t ctx, uint64_t marker, uint64_t pos, uint64_t len, uint64_t *rc, uint64_t *next)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    Jpeg2000Tile *tile = current_tile(ctx);
    Jpeg2000CodingStyle *cod = tile ? tile->codsty : s->codsty;
    Jpeg2000QuantStyle *qnt = tile ? tile->qntsty : s->qntsty;
    uint8_t *prop = tile ? tile->properties : s->properties;
    s->g.buffer = s->g.buffer_start + pos;
    switch (marker) {
    case JPEG2000_SIZ:
        *rc = get_siz(s);
        if (!s->tile) s->numXtiles = s->numYtiles = 0;
        break;
    case JPEG2000_CAP: *rc = get_cap(s, cod); break;
    case JPEG2000_COD: *rc = get_cod(s, cod, prop); break;
    case JPEG2000_COC: *rc = get_coc(s, cod, prop); break;
    case JPEG2000_QCD: *rc = get_qcd(s, len, qnt, prop); break;
    case JPEG2000_QCC: *rc = get_qcc(s, len, qnt, prop); break;
    case JPEG2000_RGN: *rc = get_rgn(s, len); break;
    case JPEG2000_POC: *rc = progression(s, len, tile ? &tile->poc : &s->poc); break;
    case JPEG2000_SOT: *rc = tile_start(s, len); break;
    default: return false;
    }
    *next = bytestream2_tell(&s->g);
    return true;
}

bool ff_vive_j2km_plt_position(uint64_t ctx, uint64_t pos)
{
    av_log(decoder(ctx)->avctx, AV_LOG_DEBUG, "PLT marker at pos 0x%X\n", (unsigned)pos);
    return true;
}

bool ff_vive_j2km_packed_append(uint64_t ctx, uint64_t pos, uint64_t len, uint64_t in_tile,
                                uint64_t *rc, uint64_t *next)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    Jpeg2000Tile *t = current_tile(ctx);
    uint8_t **buffer = in_tile ? &t->packed_headers : &s->packed_headers;
    int *size = in_tile ? &t->packed_headers_size : &s->packed_headers_size;
    GetByteContext *stream = in_tile ? &t->packed_headers_stream : &s->packed_headers_stream;
    uint8_t *data = av_realloc(*buffer, *size + len);
    *next = pos;
    *rc = AVERROR(ENOMEM);
    if (in_tile) t->has_ppt = 1;
    if (data) {
        if (!in_tile) s->has_ppm = 1;
        *buffer = data;
        memcpy(data + *size, s->g.buffer_start + pos, len);
        *size += len;
        *stream = (GetByteContext){0};
        *next += len;
        *rc = 0;
    }
    return true;
}

bool ff_vive_j2km_packed_open(uint64_t ctx, uint64_t in_tile)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    Jpeg2000Tile *t = current_tile(ctx);
    if (in_tile) bytestream2_init(&t->packed_headers_stream, t->packed_headers, t->packed_headers_size);
    else bytestream2_init(&s->packed_headers_stream, s->packed_headers, s->packed_headers_size);
    return true;
}

bool ff_vive_j2km_tile_part(uint64_t ctx, uint64_t *end, uint64_t *part, uint64_t *ppt)
{
    Jpeg2000Tile *t = current_tile(ctx);
    *end = t->tile_part[t->tp_idx].tp_end - decoder(ctx)->g.buffer_start;
    *part = t->tp_idx;
    *ppt = t->has_ppt;
    return true;
}

bool ff_vive_j2km_packed_count(uint64_t ctx, uint64_t *wanted, uint64_t *available)
{
    GetByteContext *stream = &decoder(ctx)->packed_headers_stream;
    *wanted = bytestream2_get_be32(stream);
    *available = bytestream2_get_bytes_left(stream);
    return true;
}

bool ff_vive_j2km_packed_view(uint64_t ctx, uint64_t len)
{
    GetByteContext *stream = &decoder(ctx)->packed_headers_stream;
    Jpeg2000Tile *t = current_tile(ctx);
    bytestream2_init(&t->tile_part[t->tp_idx].header_tpg, stream->buffer, len);
    bytestream2_skip(stream, len);
    return true;
}

bool ff_vive_j2km_tile_view(uint64_t ctx, uint64_t pos, uint64_t len)
{
    Jpeg2000Tile *t = current_tile(ctx);
    bytestream2_init(&t->tile_part[t->tp_idx].tpg, decoder(ctx)->g.buffer_start + pos, len);
    return true;
}

bool ff_vive_j2km_colour(uint64_t ctx, uint64_t value) { decoder(ctx)->colour_space = value; return true; }
bool ff_vive_j2km_palette(uint64_t ctx) { decoder(ctx)->pal8 = 1; return true; }
bool ff_vive_j2km_entry(uint64_t ctx, uint64_t i, uint64_t value) { decoder(ctx)->palette[i] = value; return true; }
bool ff_vive_j2km_channel(uint64_t ctx, uint64_t i, uint64_t association) { decoder(ctx)->cdef[i] = association; return true; }

bool ff_vive_j2km_aspect(uint64_t ctx, uint64_t h, uint64_t v, uint64_t he, uint64_t ve)
{
    AVRational *sar = &decoder(ctx)->sar;
    if (INT64_MAX/h > pow(10,he) && INT64_MAX/v > pow(10,ve))
        av_reduce(&sar->den, &sar->num, h * pow(10,he), v * pow(10,ve), INT32_MAX);
    return true;
}

bool ff_vive_j2km_box_note(uint64_t ctx, uint64_t what)
{
    if (what == 2) av_log(decoder(ctx)->avctx, AV_LOG_WARNING, "RES box invalid\n");
    else avpriv_request_sample(decoder(ctx)->avctx, "%s", what ? "Unknown palette" : "Huge atom");
    return true;
}
