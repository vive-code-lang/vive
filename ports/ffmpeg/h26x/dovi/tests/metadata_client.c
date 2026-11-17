/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "libavcodec/dovi_rpu.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

static int fault, short_block;
static AVDOVIMetadata *allocated;

static AVDOVIMetadata *allocate(size_t *size)
{
    putchar('A');
    allocated = fault == 1 ? NULL : av_dovi_metadata_alloc(size);
    if (allocated && short_block)
        allocated->ext_block_size -= _Alignof(AVDOVIDmData);
    return allocated;
}

static AVBufferRef *wrap(uint8_t *data, size_t size, void (*free_cb)(void *, uint8_t *),
                         void *opaque, int flags)
{
    putchar(data == (uint8_t *)allocated ? 'W' : '!');
    return fault == 2 ? NULL : av_buffer_create(data, size, free_cb, opaque, flags);
}

static AVFrameSideData *attach(AVFrame *frame, enum AVFrameSideDataType type, AVBufferRef *buf)
{
    putchar(buf->data == (uint8_t *)allocated ? 'T' : '!');
    return fault == 3 ? NULL : av_frame_new_side_data_from_buf(frame, type, buf);
}

static void free_meta(void *p)            { putchar('F'); av_free(p); }
static void drop_buffer(AVBufferRef **p)  { putchar('D'); av_buffer_unref(p); }

#if !CHECKED
#include "stock_context.inc"
#else
#include "vive_dovi_context_adapter.h"
#endif
#define av_dovi_metadata_alloc allocate
#define av_buffer_create wrap
#define av_frame_new_side_data_from_buf attach
#define av_free free_meta
#define av_buffer_unref drop_buffer
#if !CHECKED
#include "stock_metadata.inc"
#else
#include "vive_dovi_metadata_adapter.h"
#endif
#undef av_free

static void output(int value) { fwrite(&value, sizeof(value), 1, stdout); }

static void metadata(DOVIContext *s)
{
    AVDOVIMetadata *out = (void *)(uintptr_t)1;
    AVFrame *frame = av_frame_alloc();
    int size = ff_dovi_get_metadata(s, &out);
    AVFrameSideData *old = av_frame_new_side_data(frame, AV_FRAME_DATA_DOVI_RPU_BUFFER, 2);
    output(size);
    output(out == (void *)(uintptr_t)1);
    if (size > 0) {
        fwrite(out, size, 1, stdout);
        av_free(out);
    }
    output(ff_dovi_attach_side_data(s, frame));
    output(frame->nb_side_data);
    output(frame->side_data[0] == old);
    if (frame->nb_side_data > 1) {
        const AVFrameSideData *sd = frame->side_data[1];
        output(sd->type);
        output(sd->data == (uint8_t *)allocated);
        fwrite(sd->data, sd->size, 1, stdout);
    }
    av_frame_free(&frame);
}

static void destroyed(AVRefStructOpaque id, void *obj) { output((intptr_t)id.nc); }

static void init_context(DOVIContext *s, int id)
{
    memset(s, 0, sizeof(*s));
    s->logctx = (void *)(intptr_t)id;
    memset(&s->cfg, id, sizeof(s->cfg));
    memset(&s->header, 2 * id, sizeof(s->header));
    s->enable = id;
    s->rpu_buf_sz = 77 + id;
    s->rpu_buf = av_mallocz(s->rpu_buf_sz);
    s->rpu_buf[0] = id + 1;
    s->dm = av_refstruct_alloc_ext(sizeof(*s->dm), 0, (void *)(intptr_t)id, destroyed);
    s->color = s->dm;
    for (int i = 0; i < FF_ARRAY_ELEMS(s->vdr); i += 3)
        s->vdr[i] = av_refstruct_alloc_ext(sizeof(*s->vdr[i]), 0,
                                           (void *)(intptr_t)(id + i + 1), destroyed);
    s->vdr[1] = av_refstruct_ref(s->vdr[0]);
    s->mapping = s->vdr[3];
    s->ext_blocks = av_refstruct_alloc_ext(sizeof(*s->ext_blocks), 0,
                                           (void *)(intptr_t)(id + 17), destroyed);
}

static void observe(const DOVIContext *s)
{
    output((intptr_t)s->logctx);
    output(s->enable);
    output(s->rpu_buf_sz);
    output(s->rpu_buf ? s->rpu_buf[0] : -1);
    output(s->color == s->dm);
    output(s->mapping == s->vdr[3]);
    output(s->dm ? av_refstruct_exclusive(s->dm) : -1);
    output(s->ext_blocks ? av_refstruct_exclusive(s->ext_blocks) : -1);
    for (int i = 0; i < FF_ARRAY_ELEMS(s->vdr); i++)
        output(s->vdr[i] ? av_refstruct_exclusive(s->vdr[i]) : -1);
    fwrite(&s->cfg, sizeof(s->cfg), 1, stdout);
    fwrite(&s->header, sizeof(s->header), 1, stdout);
}

int main(void)
{
    AVDOVIDataMapping map;
    AVDOVIColorMetadata color;
    DOVIExt ext;
    DOVIContext s = { 0 }, a, b;

    for (unsigned i = 0; i < sizeof(map); i++)   ((uint8_t *)&map)[i] = i;
    for (unsigned i = 0; i < sizeof(color); i++) ((uint8_t *)&color)[i] = i + 3;
    for (unsigned i = 0; i < sizeof(ext); i++)   ((uint8_t *)&ext)[i] = i / 7;
    memset(&s.header, 0xf4, sizeof(s.header));
    for (int layout = 0; layout < 8; layout++) {
        s.mapping = layout & 1 ? &map : NULL;
        s.color = layout & 2 ? &color : NULL;
        s.ext_blocks = layout & 4 ? &ext : NULL;
        for (int size = 0; size < 3; size++) {
            ext.num_static = (int[]){ -1, 2, 7 }[size];
            ext.num_dynamic = (int[]){ 0, 7, 25 }[size];
            for (short_block = 0; short_block < 2; short_block++)
                for (fault = 0; fault < 4; fault++)
                    metadata(&s);
        }
    }
    init_context(&a, 20);
    init_context(&b, 40);
    av_refstruct_replace(&b.vdr[6], a.vdr[6]);
    ff_dovi_ctx_replace(&b, &a); observe(&a); observe(&b);
    ff_dovi_ctx_replace(&b, &b); observe(&b);
    ff_dovi_ctx_flush(&a);       observe(&a); observe(&b);
    ff_dovi_ctx_unref(&b);       observe(&b);
    ff_dovi_ctx_unref(&a);       observe(&a);
    for (int profile = 0; profile < 4; profile++)
        for (int flags = 0; flags < 8; flags++)
            for (int depth = 8; depth <= 16; depth++) {
                AVDOVIRpuDataHeader h = { .vdr_rpu_profile = profile, .vdr_bit_depth = depth,
                    .bl_video_full_range_flag = flags & 1, .el_spatial_resampling_filter_flag = flags & 2,
                    .disable_residual_flag = flags & 4 };
                output(ff_dovi_guess_profile_hevc(&h));
            }
    return ferror(stdout);
}
