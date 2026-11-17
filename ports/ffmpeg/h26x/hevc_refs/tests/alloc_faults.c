/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"
#include "libavutil/stereo3d.h"
#include "libavcodec/decode.h"
#include "libavcodec/hevc/hevcdec.h"
#include "libavcodec/progressframe.h"
#include "libavcodec/thread.h"
#include <stdio.h>

enum Step { PROGRESS = 1, LCEVC, VIEW, STEREO, BUFFER, LISTS, MOTION, TABLE,
            HARDWARE, REPLACE, RETAIN, REPORT, DROP };
enum Layout { MONO, LEFT, RIGHT, UNSPEC, ALPHA, OUTSIDE };

static HEVCContext decoder;
static HEVCPPS pps;
static HEVCSPS sps;
static HEVCVPS vps;
static AVCodecContext codec;
static AVFrame fresh, base;
static AVBufferRef storage, base_storage, lcevc;
static AVFrameSideData metadata;
static AVStereo3D observed_stereo;
static RefPicListTab lists[2], *ctbs[4];
static MvField motion;
static uint8_t pixels[64], base_pixels[64];
static int view_id, failing, layout;

/* Capture the resource set at the point of release. Both versions use the
 * same FFmpeg ABI and fixtures and may acquire a resource only once. */
struct Observation {
    struct { int step; uint64_t value; } events[DROP + 1];
    unsigned events_used;
    int status, flags, view, eye, pitch;
    uintptr_t result, current, lcevc, buffer, data;
    RefPicListTab *ctbs[4];
    uint8_t pixels[64], base_pixels[64];
};
static struct Observation trace;

static int step(enum Step id, uint64_t value)
{
    trace.events[trace.events_used].step = id;
    trace.events[trace.events_used++].value = value;
    return id != failing;
}

static int progress(ProgressFrame *tf)
{
    if (!step(PROGRESS, 0)) return AVERROR(ENOMEM);
    tf->f = &fresh;
    return 0;
}

static int take_lcevc(AVBufferRef **buf)
{
    if (!step(LCEVC, !!*buf)) return AVERROR(ENOMEM);
    *buf = NULL;
    return 0;
}

static AVFrameSideData *new_view(void)
{
    metadata.data = (uint8_t *)&view_id;
    return step(VIEW, 0) ? &metadata : NULL;
}

static int picture_buffer(AVFrame *f)
{
    if (!step(BUFFER, 0)) return AVERROR(ENOMEM);
    f->buf[0] = &storage;
    f->data[0] = pixels + 8;
    f->linesize[0] = 8;
    return 0;
}

static void *pool_get(void *pool)
{
    int is_motion = pool == (void *)&motion;
    return step(is_motion ? MOTION : TABLE, 0) ? pool : NULL;
}

static int hardware(void **private_data)
{
    if (!step(HARDWARE, 0)) return AVERROR(ENOMEM);
    *private_data = &view_id;
    return 0;
}

static int replace(AVBufferRef **dst, const AVBufferRef *src)
{
    if (!step(REPLACE, *dst == &storage)) return AVERROR(ENOMEM);
    *dst = (AVBufferRef *)src;
    return 0;
}

static void release(HEVCFrame *f)
{
    unsigned custody = !!f->f | (!!f->rpl << 1) | (!!f->tab_mvf << 2) |
                       (!!f->rpl_tab << 3) | (!!f->pps << 4) | (!!f->hwaccel_picture_private << 5);
    step(DROP, custody);
    f->f = NULL;
}

#define ff_progress_frame_alloc(ctx, tf) progress(tf)
#define ff_frame_new_side_data_from_buf(ctx, f, type, buf) take_lcevc(buf)
#define av_frame_side_data_new(a, b, type, size, flags) new_view()
#define av_stereo3d_create_side_data(f) (step(STEREO, 0) ? &observed_stereo : NULL)
#define ff_thread_get_buffer(ctx, f, flags) picture_buffer(f)
#undef av_refstruct_allocz
#define av_refstruct_allocz(n) (step(LISTS, n) ? lists : NULL)
#define av_refstruct_pool_get(pool) pool_get(pool)
#define ff_hwaccel_frame_priv_alloc(ctx, priv) hardware(priv)
#undef av_refstruct_ref_c
#define av_refstruct_ref_c(p) (step(RETAIN, 0), (p))
#define ff_hevc_is_alpha_video(ctx) (layout == ALPHA || layout == OUTSIDE)
#define av_frame_get_plane_buffer(f, plane) (&base_storage)
#define av_buffer_replace(dst, src) replace(dst, src)
#define ff_progress_frame_report(tf, position) step(REPORT, position)
#define ff_hevc_unref_frame(f, flags) release(f)

#define ff_hevc_set_new_ref stock_new
#define generate_missing_ref stock_missing
#include "stock_alloc.inc"
#undef ff_hevc_set_new_ref
#undef generate_missing_ref
#include "planes_adapter.h"
#include "alloc_adapter.h"

bool ff_vive_hdpb_slot(uint64_t layer, uint64_t i, uint64_t *live, uint64_t *poc,
                       uint64_t *flags, uint64_t *base_index)
{
    const HEVCFrame *f = &((HEVCLayerContext *)(uintptr_t)layer)->DPB[i];
    *live = !!f->f; *poc = (uint32_t)f->poc; *flags = f->flags;
    *base_index = (uint32_t)f->base_layer_frame;
    return true;
}

static HEVCLayerContext *setup(void)
{
    memset(&decoder, 0, sizeof(decoder));
    memset(&fresh, 0, sizeof(fresh));
    memset(&observed_stereo, 0, sizeof(observed_stereo));
    memset(&trace, 0, sizeof(trace));
    memset(ctbs, 0, sizeof(ctbs));
    memset(pixels, 0xa5, sizeof(pixels));
    memset(base_pixels, 0x69, sizeof(base_pixels));
    view_id = -1;
    decoder.cur_layer = layout == ALPHA || layout == OUTSIDE;
    HEVCLayerContext *l = &decoder.layers[decoder.cur_layer];
    l->sps = &sps; l->tab_mvf_pool = (void *)&motion; l->rpl_tab_pool = (void *)ctbs;
    decoder.avctx = &codec; decoder.pps = &pps;
    pps.sps = &sps; sps.vps = &vps; decoder.vps = &vps;
    sps.bit_depth = 8; sps.width = 4; sps.height = 3;
    sps.ctb_width = sps.ctb_height = 2;
    vps.nb_layers = layout == MONO ? 1 : 2;
    vps.view_id[decoder.cur_layer] = layout == MONO ? 0 : 1;
    decoder.sei.tdrdi.num_ref_displays = 1;
    decoder.sei.tdrdi.left_view_id[0] = layout == LEFT ? 1 : 2;
    decoder.sei.tdrdi.right_view_id[0] = layout == RIGHT ? 1 : 3;
    decoder.sei.common.lcevc.info = &lcevc;
    decoder.pkt.nb_nals = 2; decoder.sh.pic_output_flag = 1;
    decoder.sei.picture_timing.picture_struct = AV_PICTURE_STRUCTURE_TOP_FIELD;
    decoder.layers[0].DPB[0].f = &base;
    decoder.layers[0].cur_frame = &decoder.layers[0].DPB[0];
    storage.data = pixels; storage.size = layout == OUTSIDE ? 8 : sizeof(pixels);
    base.data[3] = base_pixels; base.linesize[3] = 8;
    codec.active_thread_type = FF_THREAD_FRAME;
    return l;
}

static struct Observation run(int checked, int missing)
{
    HEVCLayerContext *l = setup();
    if (missing)
        trace.result = (uintptr_t)(checked ? generate_missing_ref(&decoder, l, 7) : stock_missing(&decoder, l, 7));
    else
        trace.status = checked ? ff_hevc_set_new_ref(&decoder, l, 7) : stock_new(&decoder, l, 7);
    trace.current = (uintptr_t)decoder.cur_frame;
    trace.flags = fresh.flags; trace.eye = observed_stereo.view; trace.view = view_id;
    trace.lcevc = (uintptr_t)decoder.sei.common.lcevc.info;
    trace.buffer = (uintptr_t)fresh.buf[0]; trace.data = (uintptr_t)fresh.data[0]; trace.pitch = fresh.linesize[0];
    memcpy(trace.ctbs, ctbs, sizeof(ctbs));
    memcpy(trace.pixels, pixels, sizeof(pixels));
    memcpy(trace.base_pixels, base_pixels, sizeof(base_pixels));
    return trace;
}

int main(void)
{
    unsigned cases = 0, failed_steps = 0;
    for (layout = MONO; layout <= OUTSIDE; layout++) {
        for (failing = 0; failing <= REPLACE; failing++) {
            for (int missing = 0; missing < 2; missing++) {
                struct Observation stock = run(0, missing), checked = run(1, missing);
                if (memcmp(&stock, &checked, sizeof(stock))) {
                    fprintf(stderr, "allocation mismatch: layout %d, fault %d, missing %d\n",
                            layout, failing, missing);
                    return 1;
                }
                for (unsigned i = 0; i < stock.events_used; i++)
                    if (stock.events[i].step == failing)
                        failed_steps |= 1u << failing;
                cases++;
            }
        }
    }
    if (failed_steps != (2u << REPLACE) - 2)
        return 1;
    printf("%u allocation histories matched across all %u resource faults\n", cases, REPLACE);
    return 0;
}
