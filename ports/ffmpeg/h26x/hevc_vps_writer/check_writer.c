/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "config_components.h"
#include "libavutil/mem.h"
#include "libavcodec/hevc/ps.h"
#include "libavcodec/put_bits.h"
#include "libavcodec/bytestream.h"
#include "libavcodec/h2645_parse.h"

#if CONFIG_HEVC_QSV_ENCODER
#include "libavcodec/qsvenc_hevc.c"
#else
typedef struct QSVEncContext QSVEncContext;
#if defined(CONFIG_LIBVIVE_HEVC_QSV_HEADER) && CONFIG_LIBVIVE_HEVC_QSV_HEADER
#include <qsv_header_adapter.h>
#endif
#include "qsv-vps-helper.inc"
#endif

static unsigned serial;

static void diagnostic(void *opaque, int level, const char *fmt, va_list args)
{
    fprintf(stderr, "%u %d ", serial, level);
    vfprintf(stderr, fmt, args);
}

static void profile(PTLCommon *p, unsigned id, uint32_t seed)
{
    p->profile_idc = id;
    p->profile_space = seed >> 4 & 3;
    p->tier_flag = seed & 1;
    for (unsigned i = 0; i < 32; ++i)
        p->profile_compatibility_flag[i] = seed >> i & 1;
    p->progressive_source_flag = seed >> 2 & 1;
    p->interlaced_source_flag = seed >> 7 & 1;
    p->non_packed_constraint_flag = seed >> 11 & 1;
    p->frame_only_constraint_flag = seed >> 21 & 1;
    p->level_idc = (uint8_t)(seed >> 8);
}

static void emit(int ret, unsigned unchanged, const uint8_t *data, unsigned size)
{
    int32_t fields[] = { ret, unchanged, size };
    fwrite(fields, sizeof(fields), 1, stdout);
    if (size)
        fwrite(data, 1, size, stdout);
}

static void direct(const uint32_t *h)
{
    const uint32_t values[] = { 0, 1, 15, 254, 255, 256, 4095, 65534 };
    HEVCVPS v = {0}, before;
    uint32_t seed = h[2], cap = h[14] ? h[14] : sizeof(v), misalignment = 8 + (seed & 7);
    uint8_t *arena = av_malloc(misalignment + cap + 8);
    memset(arena, h[1], misalignment + cap + 8);
    v.vps_id = h[13] ^ 15;
    v.vps_max_layers = h[4];
    v.vps_max_sub_layers = h[5];
    v.vps_temporal_id_nesting_flag = (seed >> 1) & 1;
    v.vps_sub_layer_ordering_info_present_flag = h[8] & 1;
    v.vps_timing_info_present_flag = h[8] >> 1 & 1;
    v.vps_poc_proportional_to_timing_flag = h[8] >> 2 & 1;
    v.vps_max_layer_id = seed % 64;
    v.vps_num_layer_sets = h[11];
    v.vps_num_hrd_parameters = h[12];
    v.vps_num_units_in_tick = h[9];
    v.vps_time_scale = h[10];
    v.vps_num_ticks_poc_diff_one = 1 + values[seed % FF_ARRAY_ELEMS(values)];
    profile(&v.ptl.general_ptl, h[3], seed);
    for (unsigned i = 0; i < HEVC_MAX_SUB_LAYERS; ++i) {
        profile(&v.ptl.sub_layer_ptl[i], (h[3] + i + 1) % 32, seed ^ (0x9e3779b9U * (i + 1)));
        v.ptl.sub_layer_profile_present_flag[i] = h[6] >> i & 1;
        v.ptl.sub_layer_level_present_flag[i] = h[7] >> i & 1;
        v.vps_max_dec_pic_buffering[i] = 1 + values[(seed + i) % FF_ARRAY_ELEMS(values)];
        v.vps_num_reorder_pics[i] = values[(seed + i + 2) % FF_ARRAY_ELEMS(values)];
        v.vps_max_latency_increase[i] = values[(seed + i + 5) % FF_ARRAY_ELEMS(values)] - 1U;
    }
    memcpy(&before, &v, sizeof(v));
    int ret = ff_hevc_encode_nal_vps(&v, h[13], arena + misalignment, cap);
    emit(ret, !memcmp(&v, &before, sizeof(v)), arena, misalignment + cap + 8);
    av_free(arena);
}

static int qsv(const uint32_t *h)
{
    AVCodecContext *ctx = avcodec_alloc_context3(NULL);
    unsigned size = h[14];
    ctx->extradata = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (fread(ctx->extradata, 1, size, stdin) != size)
        return 1;
    uintptr_t before = (uintptr_t)ctx->extradata;
    ctx->extradata_size = size;
    if (h[1])
        av_max_alloc(h[1]);
    int ret = generate_fake_vps(NULL, ctx);
    if (h[1])
        av_max_alloc(INT_MAX);
    emit(ret, before == (uintptr_t)ctx->extradata, ctx->extradata,
         ctx->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE);
    avcodec_free_context(&ctx);
    return 0;
}

int main(int argc, char **argv)
{
    uint32_t header[15];
    if (argc == 2 && !strcmp(argv[1], "reservoir")) {
        printf("%zu\n", sizeof(BitBuf));
        return 0;
    }
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(diagnostic);
    while (fread(header, sizeof(header), 1, stdin) == 1) {
        if (header[0]) {
            if (qsv(header))
                return 1;
        } else {
            direct(header);
        }
        ++serial;
    }
    return ferror(stdin) || ferror(stdout);
}
