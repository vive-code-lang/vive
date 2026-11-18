/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Compare the actual FFHWAccel entry points down to their driver submissions.
 * Both objects use the SDK installed for the configured FFmpeg build.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavcodec/decode.h"
#include "libavcodec/hwaccel_internal.h"
#include "libavcodec/internal.h"
#include "libavcodec/nvdec.h"
#include "libavcodec/vaapi_decode.h"
#include "libavcodec/vdpau_internal.h"
#include "libavcodec/vp9shared.h"
#include "libavutil/pixdesc.h"

#define BACKEND(name) extern const FFHWAccel ff_vp9_##name##_hwaccel, original_vp9_##name
BACKEND(nvdec);
BACKEND(vaapi);
BACKEND(vdpau);

typedef struct Submission {
    uint8_t bytes[2 * sizeof(CUVIDPICPARAMS) + sizeof(VASliceParameterBufferVP9) + 1024];
    size_t length;
} Submission;
static Submission *receipt;
static int status[3], n_events;
static uint32_t rng = 0xdd2e96c7;
static uint32_t next_value(void) { rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5; return rng; }
static void record(const void *data, size_t size)
{
    if (size > sizeof(receipt->bytes) - receipt->length) abort();
    memcpy(receipt->bytes + receipt->length, data, size);
    receipt->length += size;
}
static void number(uint32_t v) { record(&v, sizeof(v)); }
static int event(unsigned tag) { number(tag); return status[n_events++ % 3]; }

#define WRAP(name) extern __typeof__(ff_##name) __wrap_ff_##name
WRAP(nvdec_start_frame);
WRAP(vaapi_decode_make_param_buffer);
WRAP(vaapi_decode_make_slice_buffer);
WRAP(vaapi_decode_cancel);
WRAP(vaapi_decode_issue);
WRAP(vdpau_common_start_frame);
WRAP(vdpau_common_end_frame);
WRAP(vdpau_add_buffer);
WRAP(vdpau_common_init);

int __wrap_ff_nvdec_start_frame(AVCodecContext *ctx, AVFrame *frame) { return event(1); }
int __wrap_ff_vaapi_decode_make_param_buffer(AVCodecContext *ctx, VAAPIDecodePicture *pic, int type,
                                               const void *data, size_t size)
{
    number(pic->output_surface); number(type); record(data, size);
    return event(2);
}
int __wrap_ff_vaapi_decode_make_slice_buffer(AVCodecContext *ctx, VAAPIDecodePicture *pic,
                                               const void *params, int count, size_t size,
                                               const void *data, size_t data_size)
{
    number(count); record(params, size); number(data_size); record(data, data_size);
    return event(3);
}
int __wrap_ff_vaapi_decode_cancel(AVCodecContext *ctx, VAAPIDecodePicture *pic) { return event(4); }
int __wrap_ff_vaapi_decode_issue(AVCodecContext *ctx, VAAPIDecodePicture *pic) { return event(5); }
int __wrap_ff_vdpau_common_start_frame(struct vdpau_picture_context *pic, const uint8_t *data, uint32_t size)
{
    number(size); record(data, size); return event(6);
}
int __wrap_ff_vdpau_common_end_frame(AVCodecContext *ctx, AVFrame *pic, struct vdpau_picture_context *state)
{
    return event(7);
}
int __wrap_ff_vdpau_add_buffer(struct vdpau_picture_context *pic, const uint8_t *data, uint32_t size)
{
    number(size); record(data, size); return event(8);
}
int __wrap_ff_vdpau_common_init(AVCodecContext *ctx, VdpDecoderProfile profile, int level)
{
    number(profile); number(level); return event(9);
}

static VP9SharedContext shared;
static AVCodecInternal internal;
static AVCodecContext ctx;
static AVFrame frames[9];
static NVDECFrame surfaces[9];
static FrameDecodeData fdd[9];
static uint8_t data[31];
static unsigned packet_size;

static void input(unsigned k)
{
    VP9BitstreamHeader *h = &shared.h;
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV444P, AV_PIX_FMT_YUV420P10, AV_PIX_FMT_YUV422P12,
        AV_PIX_FMT_YUV444P12, AV_PIX_FMT_GBRP
    };
    for (size_t i = 0; i < sizeof(*h); ++i) ((uint8_t *)h)[i] = next_value();
    ctx.internal = &internal; ctx.priv_data = &shared;
    ctx.width = 1 + next_value() % 8200; ctx.height = 1 + next_value() % 4352;
    ctx.sw_pix_fmt = formats[k % (sizeof(formats) / sizeof(*formats))];
    ctx.colorspace = k % 24; ctx.profile = k % 8 - 2; ctx.level = next_value() % 64;
    for (unsigned i = 0; i < 9; ++i) {
        surfaces[i].idx = next_value() & 31;
        surfaces[i].ref_idx = next_value() & 31;
        fdd[i].hwaccel_priv = &surfaces[i];
        frames[i].private_ref = i && (next_value() & 3) == 0 ? NULL : &fdd[i];
        frames[i].data[3] = (uint8_t *)(uintptr_t)next_value();
        if (i) shared.refs[i - 1].f = (next_value() & 3) ? &frames[i] : NULL;
    }
    frames[0].width = ctx.width + k % 5; frames[0].height = ctx.height + k % 3;
    shared.frames[0].tf.f = frames;
    h->profile &= 3; h->bpp = 8 + 2 * (k % 3); h->keyframe &= 1; h->invisible &= 1;
    h->errorres &= 1; h->intraonly &= 1; h->resetctx &= 3; h->highprecisionmvs &= 1; h->refreshctx &= 1;
    h->parallelmode &= 1; h->framectxid &= 3; h->filtermode = next_value() % 5;
    h->filter.level &= 63; h->filter.sharpness &= 7; h->lf_delta.enabled &= 1;
    h->lossless &= 1; h->segmentation.enabled &= 1; h->segmentation.temporal &= 1;
    h->segmentation.absolute_vals &= 1; h->segmentation.update_map &= 1;
    h->tiling.log2_tile_cols %= 7; h->tiling.log2_tile_rows %= 3;
    h->uncompressed_header_size &= 127; h->compressed_header_size &= 65535;
    for (unsigned i = 0; i < 3; i++) { h->refidx[i] &= 7; h->signbias[i] &= 1; }
    for (unsigned i = 0; i < 8; i++) {
        h->segmentation.feat[i].q_enabled &= 1; h->segmentation.feat[i].lf_enabled &= 1;
        h->segmentation.feat[i].ref_enabled &= 1; h->segmentation.feat[i].skip_enabled &= 1;
        h->segmentation.feat[i].ref_val &= 3;
    }
    for (unsigned i = 0; i < sizeof(data); i++) data[i] = next_value();
    packet_size = k % (sizeof(data) + 1);
    static const int outcomes[] = { 0, AVERROR(ENOMEM), 17, AVERROR_INVALIDDATA, 0 };
    for (unsigned i = 0; i < 3; i++) status[i] = outcomes[(k >> (i * 2)) % 5];
}

enum API { CUDA, VA, VDP };
static void exercise(enum API api, const FFHWAccel *ops, Submission *r, unsigned k)
{
    NVDECContext nv = { 0 };
    VAAPIDecodePicture va = { 0 };
    struct vdpau_picture_context vdp = { 0 };
    receipt = r; n_events = 0; r->length = 0;
    memset(&nv.pic_params, 0xa5, sizeof(nv.pic_params)); memset(&vdp.info.vp9, 0x5a, sizeof(vdp.info.vp9));
    shared.frames[0].hwaccel_picture_private = api == VA ? (void *)&va : (void *)&vdp;
    internal.hwaccel_priv_data = &nv;
    if (api == VDP) number(ops->init(&ctx));
    enum AVPixelFormat format = ctx.sw_pix_fmt;
    if (api == VDP && k % 11 == 0) ctx.sw_pix_fmt = AV_PIX_FMT_NONE;
    number(ops->start_frame(&ctx, NULL, data, packet_size)); ctx.sw_pix_fmt = format;
    if (api == CUDA) { record(&nv.pic_params, sizeof(nv.pic_params)); return; }
    if (api == VDP) record(&vdp.info.vp9, sizeof(vdp.info.vp9));
    number(ops->decode_slice(&ctx, data, packet_size));
    number(ops->end_frame(&ctx));
}

int main(void)
{
    const FFHWAccel *stock[] = { &original_vp9_nvdec, &original_vp9_vaapi, &original_vp9_vdpau };
    const FFHWAccel *vive[] = { &ff_vp9_nvdec_hwaccel, &ff_vp9_vaapi_hwaccel, &ff_vp9_vdpau_hwaccel };
    for (unsigned k = 0; k < 16384; ++k) {
        input(k);
        for (unsigned i = 0; i < 3; ++i) {
            Submission a, b;
            exercise(i, stock[i], &a, k); exercise(i, vive[i], &b, k);
            if (a.length != b.length || memcmp(a.bytes, b.bytes, a.length)) {
                size_t n = 0;
                while (n < a.length && n < b.length && a.bytes[n] == b.bytes[n]) ++n;
                fprintf(stderr, "%s history %u differs at byte %zu (%zu vs %zu bytes): %02x vs %02x\n",
                        stock[i]->p.name, k, n, a.length, b.length, a.bytes[n], b.bytes[n]);
                return 1;
            }
        }
    }
    puts("49,152 registered NVDEC, VAAPI and VDPAU device submissions matched (16,384 each), including SDK field bytes, missing references, slice bytes, cancellation, and driver refusal.");
    return 0;
}
