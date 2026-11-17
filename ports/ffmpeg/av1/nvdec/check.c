/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/av1dec.h"
#include "libavcodec/decode.h"
#include "libavcodec/hwaccel_internal.h"
#include "libavcodec/internal.h"
#include "libavcodec/nvdec.h"
#undef NDEBUG
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern const FFHWAccel oracle_av1_nvdec, ff_av1_nvdec_hwaccel;
static int start_status, separate, allocations, refuse;

int ff_nvdec_start_frame_sep_ref(AVCodecContext *c, AVFrame *f, int grain)
{
    separate = grain;
    return start_status;
}
int ff_nvdec_get_ref_idx(AVFrame *f) { return f ? (int)f->pts : 255; }
int ff_nvdec_decode_init(AVCodecContext *c) { return 0; }
int ff_nvdec_decode_uninit(AVCodecContext *c) { return 0; }
int ff_nvdec_simple_end_frame(AVCodecContext *c) { return 0; }
int ff_nvdec_frame_params(AVCodecContext *c, AVBufferRef *f, int dpb, int supports_444)
{
    return dpb;
}

/* The callbacks share the same allocator contract and failure injection. */
void *av_fast_realloc(void *ptr, unsigned *capacity, size_t size)
{
    allocations++;
    if (allocations == refuse)
        return NULL;
    if (ptr && size <= *capacity)
        return ptr;
    void *next = realloc(ptr, size);
    assert(next);
    memset((uint8_t *)next + *capacity, 0xa5, size - *capacity);
    *capacity = size;
    return next;
}

typedef struct Input {
    AVCodecContext av;
    AVCodecInternal internal;
    AV1DecContext s;
    AV1RawFrameHeader header;
    AV1RawSequenceHeader sequence;
    AVFrame current, references[8];
    FrameDecodeData private;
    NVDECFrame surfaces;
    TileGroupInfo tiles[64];
} Input;

static void pattern(void *object, size_t size, uint32_t seed)
{
    uint8_t *p = object;
    for (size_t i = 0; i < size; i++) {
        seed = seed * 1664525u + 1013904223u;
        p[i] = seed >> 24;
    }
}

static void setup(Input *in, unsigned k)
{
    AV1RawFrameHeader *h = &in->header;
    AV1RawSequenceHeader *seq = &in->sequence;
    in->av.internal = &in->internal;
    in->av.priv_data = &in->s;
    in->s.raw_frame_header = h;
    in->s.raw_seq = seq;
    in->s.tile_group_info = in->tiles;
    in->s.cur_frame.f = &in->current;
    in->current.private_ref = &in->private;
    in->private.hwaccel_priv = &in->surfaces;
    in->current.width = 31 + 17*k;
    in->current.height = 63 + 13*k;
    in->surfaces.idx = k & 15;
    in->surfaces.ref_idx = (3*k) & 15;
    pattern(seq, sizeof(*seq), k+1);
    pattern(h, sizeof(*h), k+777);
    pattern(&in->s.cur_frame.film_grain, sizeof(in->s.cur_frame.film_grain), k+123);
    pattern(in->s.cur_frame.gm_params, sizeof(in->s.cur_frame.gm_params), k+165);
    seq->seq_profile = k % 3;
    seq->color_config.high_bitdepth = (k / 3) & 1;
    seq->color_config.twelve_bit = (k / 6) & 1;
    seq->film_grain_params_present = (k / 2) & 1;
    in->av.export_side_data = k & 8 ? AV_CODEC_EXPORT_DATA_FILM_GRAIN : 0;
    in->s.cur_frame.film_grain.apply_grain = k & 1;
    h->frame_type = k % 4;
    h->refresh_frame_flags = k & 1 ? 0 : k;
    h->tile_cols = 1 + k % 64;
    h->tile_rows = 64 - k % 64;
    h->cdef_bits = k % 4;
    h->lr_unit_shift = k % 3;
    h->lr_uv_shift = k & 1;
    h->skip_mode_present = k & 1;
    h->primary_ref_frame = k % 8;
    for (int i = 0; i < 3; i++)
        h->lr_type[i] = (k+i) % 4;
    for (int i = 0; i < 8; i++) {
        in->references[i].width = 81*i + 4*k;
        in->references[i].height = 55*i + 8*k;
        in->references[i].pts = (3*i + k) & 31;
        in->s.ref[i].f = (i+k)%3 ? &in->references[i] : NULL;
        for (int b = 0; b < 8; b++)
            h->feature_enabled[i][b] &= 1;
        in->s.cur_frame.gm_type[i] = (k+i) % 4;
        h->is_global[i] = (k+i) & 1;
        if (i < 7)
            h->ref_frame_idx[i] = (i+3*k) % 8;
    }
}

static void pictures(Input *in)
{
    for (unsigned k = 0; k < 96; k++) {
        NVDECContext nv[2] = {0};
        int result[2], grain[2];
        setup(in, k);
        start_status = k % 13 ? 0 : AVERROR(EINVAL);
        for (int a = 0; a < 2; a++) {
            const FFHWAccel *impl = a ? &ff_av1_nvdec_hwaccel : &oracle_av1_nvdec;
            memset(&nv[a].pic_params, 0x51, sizeof(nv[a].pic_params));
            in->internal.hwaccel_priv_data = &nv[a];
            separate = -1;
            result[a] = impl->start_frame(&in->av, NULL, NULL, 0);
            grain[a] = separate;
        }
        assert(result[0] == start_status && result[1] == result[0] && grain[0] == grain[1]);
        assert(!memcmp(&nv[0].pic_params, &nv[1].pic_params, sizeof(nv[0].pic_params)));
    }
}

static void group(Input *in, NVDECContext nv[2], const uint8_t *packet, unsigned size,
                  unsigned first, unsigned last, int fail)
{
    int rc[2], calls[2];
    in->s.tg_start = first;
    in->s.tg_end = last;
    for (unsigned i = first; i <= last; i++) {
        in->tiles[i].tile_offset = i-first;
        in->tiles[i].tile_size = i+1;
    }
    for (int a = 0; a < 2; a++) {
        const FFHWAccel *impl = a ? &ff_av1_nvdec_hwaccel : &oracle_av1_nvdec;
        in->internal.hwaccel_priv_data = &nv[a];
        allocations = 0;
        refuse = fail;
        rc[a] = impl->decode_slice(&in->av, packet, size);
        calls[a] = allocations;
    }
    assert(rc[0] == (fail ? AVERROR(ENOMEM) : 0) && rc[1] == rc[0] && calls[1] == calls[0]);
    assert(nv[1].nb_slices == nv[0].nb_slices);
    assert(nv[1].slice_offsets_allocated == nv[0].slice_offsets_allocated);
    assert(nv[1].bitstream_len == nv[0].bitstream_len);
    assert(nv[1].bitstream_allocated == nv[0].bitstream_allocated);
    assert((nv[0].bitstream == packet) == (nv[1].bitstream == packet));
    if (nv[0].slice_offsets_allocated)
        assert(!memcmp(nv[0].slice_offsets, nv[1].slice_offsets, nv[0].slice_offsets_allocated));
    if (nv[0].bitstream_len)
        assert(!memcmp(nv[0].bitstream, nv[1].bitstream, nv[0].bitstream_len));
}

int main(void)
{
    Input *in = calloc(1, sizeof(*in));
    assert(in);
    pictures(in);
    uint8_t packets[3][64];
    NVDECContext nv[2] = {0};
    pattern(packets, sizeof(packets), 239);
    in->header.tile_cols = 4;
    in->header.tile_rows = 3;
    group(in, nv, packets[0], 45, 0, 2, 1);
    group(in, nv, packets[0], 45, 0, 2, 2);
    group(in, nv, packets[0], 45, 0, 2, 0);
    group(in, nv, packets[1], 55, 3, 7, 2);
    group(in, nv, packets[1], 55, 3, 7, 0);
    group(in, nv, packets[2], 51, 8, 11, 0);
    group(in, nv, packets[0], 64, 0, 11, 0);
    for (int a = 0; a < 2; a++) {
        free(nv[a].slice_offsets);
        free(nv[a].bitstream_internal);
    }
    free(in);
    puts("96 registered picture submissions and 7 tile submissions matched stock FFmpeg");
    return 0;
}
