/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/vp9dec.h"
#include "libavcodec/vulkan_decode.h"
#include "vp9_vk_private.h"

extern const FFHWAccel ff_vp9_vulkan_hwaccel, stock_vp9_vulkan_hwaccel;
static int failure_at, requested_status, prepared, submitted;
static struct Capture {
    AVFrame *frames[3];
    FFVulkanDecodePicture *pictures[3];
    AVFrame *prepare_frames[4];
    int current[4], dedicated[4];
} trace;

int ff_vk_decode_prepare_frame(FFVulkanDecodeContext *dec, AVFrame *f, FFVulkanDecodePicture *p,
                               int current, int dedicated)
{
    trace.prepare_frames[prepared] = f;
    trace.current[prepared] = current;
    trace.dedicated[prepared] = dedicated;
    return ++prepared == failure_at ? AVERROR(EIO) : 0;
}

int ff_vk_decode_frame(AVCodecContext *avctx, AVFrame *frame, FFVulkanDecodePicture *picture,
                       AVFrame *frames[], FFVulkanDecodePicture *pictures[])
{
    for (unsigned i = 0; i < 3; i++) {
        trace.frames[i] = frames[i];
        trace.pictures[i] = pictures[i];
    }
    submitted++;
    return requested_status;
}

int ff_vk_decode_add_slice(AVCodecContext *avctx, FFVulkanDecodePicture *vp,
                           const uint8_t *data, size_t size, int startcode,
                           uint32_t *nb_slices, const uint32_t **offsets) { return 0; }
int ff_vk_decode_init(AVCodecContext *avctx) { return 0; }
int ff_vk_decode_uninit(AVCodecContext *avctx) { return 0; }
int ff_vk_update_thread_context(AVCodecContext *dst, const AVCodecContext *src) { return 0; }
int ff_vk_frame_params(AVCodecContext *avctx, AVBufferRef *frames) { return 0; }
void ff_vk_decode_free_frame(AVHWDeviceContext *device, FFVulkanDecodePicture *p) {}

static uint32_t seed = 0x70ac91b3;
static unsigned next(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

int main(void)
{
    static VP9Context s;
    static AVCodecInternal internal;
    static FFVulkanDecodeContext decoder;
    static FFVulkanDecodeShared shared;
    static AVFrame frames[9];
    static VP9VulkanDecodePicture current, reference[8], initial, expected;
    VP9RawFrameHeader h;
    CodedBitstreamContext cbs = { 0 };
    CodedBitstreamVP9Context parsed;
    AVCodecContext avctx = { .priv_data = &s, .internal = &internal };
    const FFHWAccel *const engines[] = { &stock_vp9_vulkan_hwaccel, &ff_vp9_vulkan_hwaccel };
    unsigned failed = 0, referenced = 0, submissions = 0;
    av_log_set_level(AV_LOG_QUIET);
    s.cbc = &cbs;
    cbs.priv_data = &parsed;
    internal.hwaccel_priv_data = &decoder;
    decoder.shared_ctx = &shared;
    s.s.frames[CUR_FRAME] = (VP9Frame){ .frame_header = &h, .tf.f = &frames[8], .hwaccel_picture_private = &current };
    for (int i = 0; i < 9; i++) { frames[i].width = 96 + 2 * i; frames[i].height = 74 + 4 * i; }
    for (unsigned n = 0; n < 32768; n++) {
        const int profile = n & 3;
        h = (VP9RawFrameHeader){ .profile_low_bit = profile & 1, .profile_high_bit = profile >> 1,
            .ten_or_twelve_bit = (n >> 2) & 1, .color_range = n & 1, .color_space = next() & 7,
            .frame_type = next() & 1, .allow_high_precision_mv = next() & 1, .refresh_frame_context = next() & 1,
            .frame_parallel_decoding_mode = next() & 1, .error_resilient_mode = next() & 1, .intra_only = next() & 1,
            .segmentation_enabled = next() & 1, .segmentation_update_map = next() & 1, .segmentation_temporal_update = next() & 1,
            .segmentation_update_data = next() & 1, .segmentation_abs_or_delta_update = next() & 1,
            .loop_filter_delta_enabled = next() & 1, .loop_filter_delta_update = next() & 1, .loop_filter_level = next() & 63,
            .loop_filter_sharpness = next() & 7, .frame_context_idx = next() & 3, .reset_frame_context = next() & 3,
            .refresh_frame_flags = next(), .raw_interpolation_filter_type = next() & 3, .is_filter_switchable = next() & 1,
            .base_q_idx = next(), .delta_q_y_dc = (int)(next() % 31) - 15, .delta_q_uv_dc = (int)(next() % 31) - 15,
            .delta_q_uv_ac = (int)(next() % 31) - 15, .tile_cols_log2 = next() % 7, .tile_rows_log2 = next() % 3 };
        avctx.sw_pix_fmt = (enum AVPixelFormat[]){ AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV444P,
                                                   AV_PIX_FMT_YUV420P10, AV_PIX_FMT_YUV422P12 }[profile];
        for (size_t i = 0; i < sizeof(parsed); i++) ((uint8_t *)&parsed)[i] = next();
        for (unsigned i = 0; i < 8; i++) {
            const unsigned shared_slot = next() % (1 + i);
            VP9VulkanDecodePicture *p = &reference[shared_slot];
            p->frame_id = n % 3 ? shared_slot : (shared_slot * 3 + (n & 1)) % 32;
            p->vp.view.ref[0] = (VkImageView)(uintptr_t)(0x100 + shared_slot);
            VP9Frame *r = &s.s.ref_frames[i];
            r->hwaccel_picture_private = next() % 7 ? p : NULL;
            r->tf.f = r->hwaccel_picture_private && next() % 5 ? &frames[shared_slot] : NULL;
            if (i < 4) { h.update_ref_delta[i] = next() & 1; h.ref_frame_sign_bias[i] = next() & 1; }
            if (i < 3) h.ref_frame_idx[i] = next() & 7;
            if (i < 2) h.update_mode_delta[i] = next() & 1;
            for (unsigned j = 0; j < 4; j++) { parsed.feature_enabled[i][j] &= 1; parsed.feature_sign[i][j] &= 1; }
        }
        s.s.h.invisible = next() & 1;
        s.s.h.use_last_frame_mvs = next() & 1;
        s.s.h.uncompressed_header_size = next() & 255;
        s.s.h.compressed_header_size = next() & 65535;
        decoder.dedicated_dpb = (n >> 4) & 1;
        shared.common.layered_dpb = (n >> 5) & 1;
        memset(&initial, 0, sizeof(initial));
        initial.frame_id_set = (n >> 6) & 1;
        initial.frame_id = next() & 31;
        initial.vp.view.out[0] = (VkImageView)(uintptr_t)0x223;
        initial.vp.view.ref[0] = (VkImageView)(uintptr_t)0x224;
        failure_at = n % 7;
        requested_status = n % 5 == 0 ? AVERROR(EAGAIN) : 0;
        int status = 0, prepares = 0, ends = 0;
        struct Capture original;
        for (int e = 0; e < 2; e++) {
            current = initial;
            memset(&trace, 0, sizeof(trace));
            prepared = submitted = 0;
            int rc = engines[e]->start_frame(&avctx, NULL, NULL, 0);
            if (rc >= 0) rc = engines[e]->end_frame(&avctx);
            if (!e) {
                expected = current; original = trace; status = rc; prepares = prepared; ends = submitted;
            } else if (rc != status || prepared != prepares || submitted != ends ||
                       memcmp(&trace, &original, sizeof(trace)) || memcmp(&current, &expected, sizeof(current))) {
                fprintf(stderr, "Vulkan VP9 request %u differs (profile %d, status %d/%d, prepares %d/%d)\n",
                        n, profile, status, rc, prepares, prepared);
                return 1;
            }
        }
        failed += !ends;
        submissions += ends;
        if (ends) referenced += current.vp.decode_info.referenceSlotCount;
    }
    printf("32768 registered VP9 Vulkan requests matched across all four profiles: %u failed prepares, "
           "%u submitted pictures, %u reference slots\n", failed, submissions, referenced);
    return 0;
}
