/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/cbs.h"
#include "libavcodec/hw_base_encode_h265.h"
#include "libavutil/hwcontext.h"
#include "libavutil/pixdesc.h"

int stock_hevc_parameters(FFHWBaseEncodeContext *, AVCodecContext *,
                          FFHWBaseEncodeH265 *, FFHWBaseEncodeH265Opts *);

static char notice[300];
static int log_priority;

static void capture_log(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_VERBOSE) {
        vsnprintf(notice, sizeof(notice), format, args);
        log_priority = level;
    }
}

static int annex_b(FFHWBaseEncodeH265 *picture, AVPacket *packet)
{
    CodedBitstreamContext *writer = NULL;
    CodedBitstreamFragment fragment = { 0 };
    void *const headers[] = { &picture->raw_vps, &picture->raw_sps, &picture->raw_pps };
    int ret = ff_cbs_init(&writer, AV_CODEC_ID_HEVC, NULL);
    if (ret < 0)
        return ret;
    for (int i = 0; i < FF_ARRAY_ELEMS(headers); i++) {
        H265RawNALUnitHeader *header = headers[i];
        ret = ff_cbs_insert_unit_content(&fragment, -1, header->nal_unit_type, headers[i], NULL);
        if (ret < 0)
            goto done;
    }
    ret = ff_cbs_write_packet(writer, packet, &fragment);
    if (ret >= 0) {
        ff_cbs_fragment_reset(&fragment);
        ret = ff_cbs_read_packet(writer, &fragment, packet);
        if (!ret && (fragment.nb_units != 3 || fragment.units[0].type != HEVC_NAL_VPS ||
                     fragment.units[1].type != HEVC_NAL_SPS || fragment.units[2].type != HEVC_NAL_PPS))
            ret = AVERROR_INVALIDDATA;
    }
done:
    ff_cbs_fragment_free(&fragment);
    ff_cbs_close(&writer);
    return ret;
}

static int emit_headers(int native, int width, int height, int depth)
{
    static FFHWBaseEncodeH265 common;
    AVCodecContext *codec = avcodec_alloc_context3(NULL);
    AVHWFramesContext input = { .sw_format = depth == 8 ? AV_PIX_FMT_YUV420P : AV_PIX_FMT_YUV420P10LE };
    FFHWBaseEncodeContext base = { .input_frames = &input, .surface_width = FFALIGN(width, 8),
                                   .surface_height = FFALIGN(height, 8), .gop_size = 1 };
    FFHWBaseEncodeH265Opts options = { .fixed_qp_idr = 26, .nb_slices = 1 };
    AVPacket packet = { 0 };
    codec->width = width;
    codec->height = height;
    codec->profile = depth == 8 ? AV_PROFILE_HEVC_MAIN : AV_PROFILE_HEVC_MAIN_10;
    codec->level = AV_LEVEL_UNKNOWN;
    codec->bit_rate = 1000000;
    codec->framerate = (AVRational){ 25, 1 };
    codec->time_base = (AVRational){ 1, 25 };
    codec->sample_aspect_ratio = (AVRational){ 1, 1 };
    int ret = native ? stock_hevc_parameters(&base, codec, &common, &options)
                     : ff_hw_base_encode_init_params_h265(&base, codec, &common, &options);
    if (!ret) ret = annex_b(&common, &packet);
    if (!ret && fwrite(packet.data, 1, packet.size, stdout) != packet.size) ret = AVERROR(EIO);
    av_packet_unref(&packet);
    avcodec_free_context(&codec);
    return ret < 0;
}

static void fill_axis(int *sizes, int n, int blocks, int uneven)
{
    for (int i = 0; i < n; i++)
        sizes[i] = (i + 1) * blocks / n - i * blocks / n;
    if (uneven && n >= 2 && sizes[1] >= 2) {
        sizes[0]++;
        sizes[1]--;
    }
}

int main(int argc, char **argv)
{
    if (argc == 5)
        return emit_headers(!strcmp(argv[1], "original"), atoi(argv[2]), atoi(argv[3]), atoi(argv[4]));
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_YUV420P, AV_PIX_FMT_NV12, AV_PIX_FMT_YUV420P10LE,
        AV_PIX_FMT_YUV422P10LE, AV_PIX_FMT_YUV444P12LE, AV_PIX_FMT_YUVA420P,
        AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY16LE, AV_PIX_FMT_YUV420P16LE,
        AV_PIX_FMT_YUV410P, AV_PIX_FMT_YUV411P,
    };
    static const AVRational sars[] = { { 1, 1 }, { 12, 11 }, { 160, 99 }, { 313, 997 },
                                       { 0, 1 }, { 1, INT_MAX }, { INT_MAX, 1 }, { 1, 0 } };
    static FFHWBaseEncodeH265 original, actual;
    AVCodecContext *codec = avcodec_alloc_context3(NULL);
    AVHWFramesContext frames = { 0 };
    FFHWBaseEncodeContext base = { .input_frames = &frames };
    unsigned accepted = 0, refused = 0, serial = 0, refused_wire = 0, bytes = 0, auto_level = 0, high_tier = 0;
    av_log_set_level(AV_LOG_VERBOSE);
    av_log_set_callback(capture_log);
    for (int i = 0; i < 384; i++) {
        FFHWBaseEncodeH265Opts opts = { 0 };
        AVPacket a = { 0 }, b = { 0 };
        char expected_log[sizeof(notice)];
        frames.sw_format = formats[i % FF_ARRAY_ELEMS(formats)];
        base.surface_width = i % 13 == 12 ? 30720 : i & 1 ? 1920 : 320;
        base.surface_height = i % 13 == 12 ? 17408 : i & 1 ? 1088 : 256;
        codec->width = base.surface_width - (i % 4 ? 2 : 0);
        codec->height = base.surface_height - (i % 3 ? 8 : 0);
        base.gop_size = i % 7 ? 30 : 1;
        base.b_per_p = i % 3;
        base.max_b_depth = i % 4;
        codec->profile = 1 + i % 4;
        codec->level = i % 3 ? AV_LEVEL_UNKNOWN : 120;
        codec->bit_rate = i % 13 == 12 ? INT64_C(4000000000) : 13000000;
        codec->framerate = i % 3 ? (AVRational){ 30000, 1001 } : (AVRational){ -1, 0 };
        codec->time_base = (AVRational){ 1, 90000 };
        codec->sample_aspect_ratio = sars[(i + i / 8) % FF_ARRAY_ELEMS(sars)];
        codec->color_range = i % 3;
        codec->color_primaries = i & 1 ? AVCOL_PRI_BT709 : AVCOL_PRI_UNSPECIFIED;
        codec->color_trc = i & 2 ? AVCOL_TRC_BT2020_10 : AVCOL_TRC_UNSPECIFIED;
        codec->colorspace = i & 4 ? AVCOL_SPC_BT2020_NCL : AVCOL_SPC_UNSPECIFIED;
        codec->chroma_sample_location = i % 7;
        opts.tier = i & 1;
        opts.fixed_qp_idr = 4 + i % 47;
        opts.cu_qp_delta_enabled_flag = i & 1;
        opts.nb_slices = 1 + i % 8;
        opts.tile_cols = i % 5;
        opts.tile_rows = i % 4;
        opts.slice_block_cols = (base.surface_width + 31) / 32;
        opts.slice_block_rows = (base.surface_height + 31) / 32;
        fill_axis(opts.col_width, opts.tile_cols, opts.slice_block_cols, i & 1);
        fill_axis(opts.row_height, opts.tile_rows, opts.slice_block_rows, i & 2);
        memset(&original, 0xa5, sizeof(original));
        memset(&actual, 0xa5, sizeof(actual));
        notice[0] = 0; log_priority = -1;
        int ref = stock_hevc_parameters(&base, codec, &original, &opts);
        int expected_priority = log_priority;
        memcpy(expected_log, notice, sizeof(notice));
        notice[0] = 0; log_priority = -1;
        int result = ff_hw_base_encode_init_params_h265(&base, codec, &actual, &opts);
        if (ref != result || strcmp(expected_log, notice) || expected_priority != log_priority ||
            memcmp(&original, &actual, sizeof(original))) {
            size_t j = 0;
            while (j < sizeof(actual) && ((uint8_t *)&original)[j] == ((uint8_t *)&actual)[j]) j++;
            fprintf(stderr, "case %d (%s), status %d/%d, first differing state byte %zu, logs %s / %s\n",
                    i, av_get_pix_fmt_name(frames.sw_format), ref, result, j, expected_log, notice);
            return 1;
        }
        if (result < 0) {
            refused++;
            continue;
        }
        accepted++;
        auto_level += strstr(notice, "Using level") != NULL;
        high_tier += strstr(notice, "8.5.") != NULL;
        if (i % 3)
            continue;
        ref = annex_b(&original, &a);
        result = annex_b(&actual, &b);
        if (ref != result || a.size != b.size || (a.size && memcmp(a.data, b.data, a.size))) {
            fprintf(stderr, "case %d serialized status %d/%d, bytes %d/%d\n", i, ref, result, a.size, b.size);
            return 1;
        }
        if (ref < 0) {
            refused_wire++;
        } else {
            serial++;
            bytes += b.size;
        }
        av_packet_unref(&a); av_packet_unref(&b);
    }
    avcodec_free_context(&codec);
    if (!serial || !refused || !auto_level || !high_tier) return 1;
    printf("384 complete raw VPS/SPS/PPS states and diagnostics, %u accepted, %u format refusals, "
           "%u automatic levels, %u level-8.5 fallbacks, %u serialized and reread triplets "
           "(%u bytes), %u matched writer refusals\n", accepted, refused, auto_level, high_tier,
           serial, bytes, refused_wire);
    return 0;
}
