/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/cbs.h"
#include "libavcodec/cbs_sei.h"
#include "libavcodec/hw_base_encode_h264.h"
#include "libavcodec/sei.h"
#include "libavutil/hwcontext.h"
#include "libavutil/pixdesc.h"

int stock_avc_parameters(FFHWBaseEncodeContext *, AVCodecContext *,
                         FFHWBaseEncodeH264 *, FFHWBaseEncodeH264Opts *);

static char notice[256];
static int priority;
static void capture_log(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_VERBOSE) {
        priority = level;
        vsnprintf(notice, sizeof(notice), format, args);
    }
}

static int write_headers(FFHWBaseEncodeH264 *fields, AVPacket *packet)
{
    CodedBitstreamContext *cbs = NULL;
    CodedBitstreamFragment fragment = { 0 };
    const int timing = fields->raw_sps.vui.nal_hrd_parameters_present_flag;
    int ret = ff_cbs_init(&cbs, AV_CODEC_ID_H264, NULL);
    if (ret < 0)
        return ret;
    ret = ff_cbs_insert_unit_content(&fragment, -1, H264_NAL_SPS, &fields->raw_sps, NULL);
    if (ret >= 0)
        ret = ff_cbs_insert_unit_content(&fragment, -1, H264_NAL_PPS, &fields->raw_pps, NULL);
    if (ret >= 0 && timing)
        ret = ff_cbs_sei_add_message(cbs, &fragment, 1, SEI_TYPE_BUFFERING_PERIOD,
                                     &fields->sei_buffering_period, NULL);
    if (ret >= 0)
        ret = ff_cbs_write_packet(cbs, packet, &fragment);
    if (ret >= 0) {
        ff_cbs_fragment_reset(&fragment);
        ret = ff_cbs_read_packet(cbs, &fragment, packet);
        if (ret >= 0 && (fragment.nb_units != 2 + timing || fragment.units[0].type != H264_NAL_SPS ||
                         fragment.units[1].type != H264_NAL_PPS))
            ret = AVERROR_INVALIDDATA;
        if (ret >= 0 && timing) {
            SEIRawMessage *message = NULL;
            ret = ff_cbs_sei_find_message(cbs, &fragment, SEI_TYPE_BUFFERING_PERIOD, &message);
            if (!ret) {
                H264RawSEIBufferingPeriod *parsed = message->payload;
                if (parsed->nal.initial_cpb_removal_delay[0] != fields->sei_buffering_period.nal.initial_cpb_removal_delay[0])
                    ret = AVERROR_INVALIDDATA;
            }
        }
    }
    ff_cbs_fragment_free(&fragment);
    ff_cbs_close(&cbs);
    return ret;
}

static int save_prefix(const char *directory, int index, AVPacket *packet)
{
    char path[1024];
    snprintf(path, sizeof(path), "%s/pcm-%d.h264", directory, index);
    FILE *out = fopen(path, "wb");
    if (!out)
        return 1;
    int error = fwrite(packet->data, 1, packet->size, out) != packet->size;
    return fclose(out) || error;
}

int main(int argc, char **argv)
{
    static const enum AVPixelFormat formats[] = { AV_PIX_FMT_YUV420P, AV_PIX_FMT_NV12, AV_PIX_FMT_YUV420P9LE,
        AV_PIX_FMT_P010LE, AV_PIX_FMT_YUV420P12LE, AV_PIX_FMT_YUV420P16LE, AV_PIX_FMT_YUVA420P,
        AV_PIX_FMT_GRAY8, AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV444P, AV_PIX_FMT_YUV411P };
    static const int profiles[] = { AV_PROFILE_H264_BASELINE, AV_PROFILE_H264_CONSTRAINED_BASELINE,
        AV_PROFILE_H264_EXTENDED, AV_PROFILE_H264_MAIN, AV_PROFILE_H264_HIGH, AV_PROFILE_H264_HIGH_10,
        AV_PROFILE_H264_HIGH_10_INTRA, AV_PROFILE_H264_HIGH_422, AV_PROFILE_H264_CAVLC_444 };
    static const AVRational sars[] = { {1, 1}, {12, 11}, {160, 99}, {313, 997}, {0, 1},
                                       {1, INT_MAX}, {INT_MAX, 1}, {1, 0}, {20, 22} };
    static const uint64_t rates[] = { 65536, 100000, 2000000, 4194304, 92500000, 2100000000,
                                     UINT64_C(0x100400000), UINT64_C(0x200000000) };
    static FFHWBaseEncodeH264 original, actual;
    AVCodecContext *av = avcodec_alloc_context3(NULL);
    AVHWFramesContext frames = {0};
    FFHWBaseEncodeContext base = { .input_frames = &frames };
    unsigned accepted = 0, refused = 0, wire = 0, sie = 0, bytes = 0, wire_refusals = 0, guessed = 0, fallback = 0;
    if (!av || argc != 2)
        return 1;
    av_log_set_level(AV_LOG_VERBOSE);
    av_log_set_callback(capture_log);
    for (int i = 0; i < 517; i++) {
        FFHWBaseEncodeH264Opts opts = {0};
        AVPacket a = {0}, b = {0};
        frames.sw_format = formats[i % FF_ARRAY_ELEMS(formats)];
        av->profile = profiles[i % FF_ARRAY_ELEMS(profiles)];
        av->level = i % 3 ? AV_LEVEL_UNKNOWN : 40;
        base.gop_size = i % 3 ? 30 : 1;
        base.max_b_depth = i % 4;
        base.b_per_p = i % 5;
        opts.mb_width = i % 13 == 0 ? 1800 : 20 + (i & 1) * 100;
        opts.mb_height = i % 13 == 0 ? 1056 : 16 + (i & 1) * 52;
        av->width = opts.mb_width * 16 - (i % 4) * 2;
        av->height = opts.mb_height * 16 - (i % 7) * 2;
        av->sample_aspect_ratio = sars[(i + i / 9) % FF_ARRAY_ELEMS(sars)];
        av->framerate = i % 3 ? (AVRational){30000, 1001} : (AVRational){-1, 0};
        av->time_base = (AVRational){1001, 60000};
        av->color_range = i % 3;
        av->color_primaries = i & 1 ? AVCOL_PRI_BT709 : AVCOL_PRI_UNSPECIFIED;
        av->color_trc = i & 2 ? AVCOL_TRC_BT709 : AVCOL_TRC_UNSPECIFIED;
        av->colorspace = i & 4 ? AVCOL_SPC_BT709 : AVCOL_SPC_UNSPECIFIED;
        av->chroma_sample_location = i % 7;
        opts.flags = (i % 3 != 1) * FF_HW_H264_SEI_TIMING;
        opts.bit_rate = rates[i % FF_ARRAY_ELEMS(rates)];
        opts.hrd_buffer_size = rates[(i + 5) % FF_ARRAY_ELEMS(rates)];
        opts.initial_buffer_fullness = opts.hrd_buffer_size * (i % 4) / 4;
        opts.cabac = i & 2;
        opts.fixed_qp_idr = i % 52;
        if (i < 4) {
            frames.sw_format = i & 2 ? AV_PIX_FMT_YUV420P10LE : AV_PIX_FMT_YUV420P;
            av->profile = i & 2 ? AV_PROFILE_H264_HIGH_10 : AV_PROFILE_H264_BASELINE;
            base.gop_size = 1;
            base.b_per_p = base.max_b_depth = 0;
            opts.mb_width = opts.mb_height = 1;
            av->width = i & 1 ? 12 : 16;
            av->height = i & 1 ? 14 : 16;
            av->level = 30;
            av->sample_aspect_ratio = (AVRational){12, 11};
            av->framerate = (AVRational){24, 1};
            opts.flags = i & 1 ? FF_HW_H264_SEI_TIMING : 0;
            opts.bit_rate = opts.hrd_buffer_size = 500000;
            opts.initial_buffer_fullness = 250000;
            opts.cabac = 0;
            opts.fixed_qp_idr = 26;
        }
        char expected[sizeof(notice)];
        memset(&original, 0xa5, sizeof(original));
        memset(&actual, 0xa5, sizeof(actual));
        priority = -1; notice[0] = 0;
        int r = stock_avc_parameters(&base, av, &original, &opts);
        int expected_priority = priority;
        memcpy(expected, notice, sizeof(notice));
        priority = -1; notice[0] = 0;
        int t = ff_hw_base_encode_init_params_h264(&base, av, &actual, &opts);
        if (r != t || expected_priority != priority || strcmp(expected, notice) ||
            memcmp(&original, &actual, sizeof(original))) {
            size_t pos = 0;
            while (pos < sizeof(actual) && ((uint8_t *)&original)[pos] == ((uint8_t *)&actual)[pos]) pos++;
            fprintf(stderr, "case %d (%s), status %d/%d, first differing state byte %zu, logs %s / %s\n",
                    i, av_get_pix_fmt_name(frames.sw_format), r, t, pos, expected, notice);
            return 1;
        }
        if (t < 0) {
            refused++;
            continue;
        }
        accepted++;
        guessed += strstr(notice, "Using level") != NULL;
        fallback += strstr(notice, "6.2.") != NULL;
        r = write_headers(&original, &a);
        t = write_headers(&actual, &b);
        if (r != t || a.size != b.size || (a.size && memcmp(a.data, b.data, a.size))) {
            fprintf(stderr, "case %d, Annex B status %d/%d, size %d/%d\n", i, r, t, a.size, b.size);
            return 1;
        }
        if (i < 4 && (t < 0 || save_prefix(argv[1], i, &b))) {
            fprintf(stderr, "PCM fixture %d: %s (%d)\n", i, notice, t);
            return 1;
        }
        if (t < 0) {
            wire_refusals++;
        } else {
            wire++;
            sie += !!opts.flags;
            bytes += b.size;
        }
        av_packet_unref(&a);
        av_packet_unref(&b);
    }
    avcodec_free_context(&av);
    if (!wire || !sie || !refused || !guessed || !fallback) return 1;
    printf("%u complete SPS/PPS/SEI/DPB states and diagnostics: %u accepted, %u format refusals, "
           "%u guessed levels, %u fallbacks; %u serialized and reread bundles (%u with buffering period, "
           "%u bytes), %u matched CBS refusals\n", accepted + refused, accepted, refused, guessed, fallback,
           wire, sie, bytes, wire_refusals);
    return 0;
}
