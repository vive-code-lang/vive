/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/av1dec.h"
#include "libavcodec/hwaccel_internal.h"
#include "libavcodec/vdpau_internal.h"
#include "libavutil/pixdesc.h"
#include "../hardware_fixture.h"
#undef NDEBUG
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern const FFHWAccel oracle_av1_vdpau, ff_av1_vdpau_hwaccel;
static const uint8_t sample[3] = { 0x12, 0, 0x32 };
static int status, calls;
static VdpDecoderProfile profile_seen;
static uint32_t level_seen;

const AVPixFmtDescriptor *av_pix_fmt_desc_get(enum AVPixelFormat fmt)
{
    static const AVPixFmtDescriptor desc = {0};
    return fmt == AV_PIX_FMT_NONE ? NULL : &desc;
}

int ff_vdpau_common_init(AVCodecContext *ctx, VdpDecoderProfile profile, int level)
{
    profile_seen = profile;
    level_seen = level;
    calls++;
    return status;
}
int ff_vdpau_common_uninit(AVCodecContext *ctx) { return 0; }
int ff_vdpau_common_frame_params(AVCodecContext *ctx, AVBufferRef *frames) { return 0; }
int ff_vdpau_common_start_frame(struct vdpau_picture_context *pic, const uint8_t *bytes, uint32_t n)
{
    assert(bytes == sample && n == sizeof(sample));
    calls++;
    return status;
}
int ff_vdpau_add_buffer(struct vdpau_picture_context *pic, const uint8_t *bytes, uint32_t n)
{
    assert(bytes == sample && n == sizeof(sample));
    calls++;
    return status;
}
int ff_vdpau_common_end_frame(AVCodecContext *ctx, AVFrame *frame, struct vdpau_picture_context *pic)
{
    calls++;
    return status;
}

typedef struct Capture {
    int started, submitted, finished, opened, calls;
    uint32_t profile, level;
    VdpPictureInfoAV1 info;
} Capture;

static void capture(const FFHWAccel *impl, AVCodecContext *ctx, Capture *out)
{
    AV1DecContext *s = ctx->priv_data;
    struct vdpau_picture_context pic = {0};
    VdpBitstreamBuffer previous[] = { { .bitstream_bytes = 417 }, { .bitstream_bytes = 31 } };
    pic.bitstream_buffers = previous;
    pic.bitstream_buffers_used = 2;
    s->cur_frame.hwaccel_picture_private = &pic;
    memset(&pic.info.av1, 0x55, sizeof(pic.info.av1));
    calls = profile_seen = level_seen = 0;
    out->opened = impl->init(ctx);
    out->started = impl->start_frame(ctx, NULL, sample, sizeof(sample));
    out->submitted = impl->decode_slice(ctx, sample, sizeof(sample));
    out->finished = impl->end_frame(ctx);
    out->calls = calls;
    out->profile = profile_seen;
    out->level = level_seen;
    memcpy(&out->info, &pic.info.av1, sizeof(out->info));
}

int main(void)
{
    AV1DecContext *s = calloc(1, sizeof(*s));
    AV1RawFrameHeader *h = calloc(1, sizeof(*h));
    AV1RawSequenceHeader seq;
    AVCodecContext ctx = { .priv_data = s };
    AVFrame refs[8] = {0};
    TileGroupInfo tiles[64];
    assert(s && h);
    s->raw_frame_header = h;
    s->raw_seq = &seq;
    s->tile_group_info = tiles;
    for (int k = 0; k < 128; k++) {
        Capture a = {0}, b = {0};
        av1_hw_seed(s, h, &seq, refs, k);
        ctx.width = 720 + k;
        ctx.height = 512 - k;
        ctx.profile = k % 4;
        ctx.level = k;
        ctx.sw_pix_fmt = k % 17 ? AV_PIX_FMT_YUV420P : AV_PIX_FMT_NONE;
        for (int i = 0; i < 8; i++)
            refs[i].data[3] = (uint8_t *)(uintptr_t)((i + k) % 7);
        h->tile_rows = 1;
        for (unsigned i = 0; i < h->tile_cols; i++)
            tiles[i] = (TileGroupInfo){ .tile_offset = i * 43, .tile_size = i + 2 };
        s->tg_start = k % 3 ? 0 : h->tile_cols / 2;
        s->tg_end = h->tile_cols - 1;
        status = k % 3 == 0 ? AVERROR(EINVAL) : k % 3 == 1 ? 1 : 0;
        capture(&oracle_av1_vdpau, &ctx, &a);
        capture(&ff_av1_vdpau_hwaccel, &ctx, &b);
        assert(!memcmp(&a, &b, sizeof(a)));
    }
    free(h);
    free(s);
    puts("128 VDPAU descriptors, tile ranges, profiles, submission counts and callback results match");
}

