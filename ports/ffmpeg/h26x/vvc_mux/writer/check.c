/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include "libavformat/vvc.c"
#include "libavutil/bprint.h"
#include <vvc_mux_writer.h>

typedef struct Capture {
    AVBPrint data, writes, log;
    unsigned calls, fail_at;
    int ret, error;
} Capture;

static AVBPrint *trace_log;

static void capture_log(void *ctx, int level, const char *fmt, va_list args)
{
    if (trace_log)
        av_vbprintf(trace_log, fmt, args);
}

static int emit(void *opaque, const uint8_t *data, int size)
{
    Capture *c = opaque;
    av_bprintf(&c->writes, "%d ", size);
    if (++c->calls == c->fail_at)
        return AVERROR(ENOSPC);
    av_bprint_append_data(&c->data, (const char *)data, size);
    return size;
}

static void run(Capture *c, VVCDecoderConfigurationRecord *r, int candidate,
                unsigned buffer, unsigned fail_at)
{
    uint8_t *buf = av_malloc(buffer);
    AVIOContext *pb = avio_alloc_context(buf, buffer, 1, c, NULL, emit, NULL);
    av_bprint_init(&c->data, 0, AV_BPRINT_SIZE_UNLIMITED);
    av_bprint_init(&c->writes, 0, AV_BPRINT_SIZE_UNLIMITED);
    av_bprint_init(&c->log, 0, AV_BPRINT_SIZE_UNLIMITED);
    c->fail_at = fail_at;
    trace_log = &c->log;
    c->ret = candidate ? vive_vvcc_write(pb, r) : vvcc_write(pb, r);
    avio_flush(pb);
    c->error = pb->error;
    trace_log = NULL;
    av_freep(&pb->buffer);
    avio_context_free(&pb);
}

static int same(const AVBPrint *a, const AVBPrint *b)
{
    return av_bprint_is_complete(a) && av_bprint_is_complete(b) && a->len == b->len &&
           !memcmp(a->str, b->str, a->len);
}

static unsigned cases, rejections, partial, traces;

static int compare(const VVCDecoderConfigurationRecord *source, unsigned n, unsigned fail_at)
{
    VVCDecoderConfigurationRecord a = *source, b = *source;
    Capture original = { 0 }, surface = { 0 };
    run(&original, &a, 0, n, fail_at);
    run(&surface, &b, 1, n, fail_at);
    int bad = original.ret != surface.ret || original.error != surface.error ||
              a.avg_frame_rate != b.avg_frame_rate || a.constant_frame_rate != b.constant_frame_rate ||
              !same(&original.data, &surface.data) || !same(&original.writes, &surface.writes) ||
              !same(&original.log, &surface.log);
    if (bad)
        fprintf(stderr, "case %u: status %d/%d, AVIO %d/%d, bytes %u/%u, writes %s/%s, trace equal %d\n",
                cases, original.ret, surface.ret, original.error, surface.error, original.data.len,
                surface.data.len, original.writes.str, surface.writes.str, same(&original.log, &surface.log));
    cases++;
    rejections += original.ret < 0;
    partial += original.error == AVERROR(ENOSPC) && original.data.len != 0;
    for (unsigned i = 0; i < original.log.len; i++)
        traces += original.log.str[i] == '\n';
    Capture *runs[] = { &original, &surface };
    for (int i = 0; i < 2; i++) {
        av_bprint_finalize(&runs[i]->log, NULL);
        av_bprint_finalize(&runs[i]->data, NULL);
        av_bprint_finalize(&runs[i]->writes, NULL);
    }
    return bad;
}

static int synthetic(void)
{
    uint8_t sample[16], *units[65];
    uint16_t lengths[65];
    for (size_t i = 0; i < sizeof(sample); i++)
        sample[i] = (i * 31 + 5) & 255;
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(units); i++) {
        units[i] = sample;
        lengths[i] = i % (sizeof(sample) + 1);
    }
    for (unsigned seed = 0; seed < 1800; seed++) {
        VVCDecoderConfigurationRecord r;
        vvcc_init(&r);
        r.ptl_present_flag = seed % 11 != 0;
        r.num_sublayers = seed % VVC_MAX_SUBLAYERS + 1;
        r.ols_idx = seed & 511;
        r.chroma_format_idc = seed & 3;
        r.bit_depth_minus8 = seed & 7;
        r.lengthSizeMinusOne = seed % 4;
        r.max_picture_width = seed * 21;
        r.max_picture_height = seed * 4 + 11;
        r.avg_frame_rate = 21;
        r.constant_frame_rate = 3;
        r.ptl.num_bytes_constraint_info = 1 + seed % sizeof(r.ptl.general_constraint_info);
        r.ptl.general_profile_idc = seed & 127;
        r.ptl.general_tier_flag = seed >> 1 & 1;
        r.ptl.general_level_idc = seed * 47;
        r.ptl.ptl_frame_only_constraint_flag = seed & 1;
        r.ptl.ptl_multilayer_enabled_flag = seed >> 2 & 1;
        for (unsigned i = 0; i < r.ptl.num_bytes_constraint_info; i++)
            r.ptl.general_constraint_info[i] = seed * 117 + (i * 41);
        for (unsigned i = 0; i + 1 < r.num_sublayers; i++) {
            r.ptl.ptl_sublayer_level_present_flag[i] = seed >> i & 1;
            r.ptl.sublayer_level_idc[i] = seed + i * 17;
        }
        r.ptl.ptl_num_sub_profiles = seed % 5;
        for (unsigned i = 0; i < r.ptl.ptl_num_sub_profiles; i++)
            r.ptl.general_sub_profile_idc[i] = 0xdef00800u * (seed + 1) ^ (i * 7941);
        const int kinds[] = { seed & 1 ? VVC_OPI_NUT : VVC_DCI_NUT, VVC_VPS_NUT, VVC_SPS_NUT,
                              VVC_PPS_NUT, VVC_PREFIX_SEI_NUT, VVC_SUFFIX_SEI_NUT };
        for (unsigned i = 0; i < NB_ARRAYS; i++) {
            VVCCNALUnitArray *a = &r.arrays[i];
            a->NAL_unit_type = kinds[i];
            a->num_nalus = ((seed >> i) % 3) + (i == SPS_INDEX || i == PPS_INDEX);
            if (seed % 19 < 7 && i == VPS_INDEX + seed % 3) {
                unsigned limit = i == PPS_INDEX ? VVC_MAX_PPS_COUNT : VVC_MAX_SPS_COUNT;
                const unsigned edge[] = { 0, 1, limit, limit + 1 };
                a->num_nalus = edge[(seed / 3) % 4];
            }
            a->array_completeness = (i ^ seed) & 1;
            a->nal_unit_length = lengths;
            a->nal_unit = units;
            r.num_of_arrays += !!a->num_nalus;
        }
        if (compare(&r, 1 + seed % 31, seed % 5))
            return 1;
    }
    return 0;
}

static int sample(const uint8_t *input, int size)
{
    VVCDecoderConfigurationRecord r;
    const uint8_t kind[] = { VVC_OPI_NUT, VVC_VPS_NUT, VVC_SPS_NUT, VVC_PPS_NUT,
                             VVC_PREFIX_SEI_NUT, VVC_SUFFIX_SEI_NUT };
    uint8_t *packet;
    if (ff_nal_parse_units_buf(input, &packet, &size) < 0)
        return 1;
    vvcc_init(&r);
    int error = 0;
    for (int pos = 0; pos + 6 <= size && !error;) {
        int n = AV_RB32(packet + pos);
        uint8_t *unit = packet + pos + 4;
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(kind); i++)
            if (unit[1] >> 3 == kind[i]) {
                error = vvcc_add_nal_unit(unit, n, 1, &r, i) < 0;
                break;
            }
        pos += 4 + n;
    }
    if (!error)
        error = compare(&r, 23, 0) || compare(&r, 3, 3);
    vvcc_close(&r);
    av_free(packet);
    return error;
}

int main(void)
{
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(capture_log);
    if (synthetic())
        return 1;
    unsigned n = 0;
    uint8_t head[4];
    while (fread(head, 1, sizeof(head), stdin) == sizeof(head)) {
        unsigned size = AV_RB32(head);
        uint8_t *input = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!input || fread(input, 1, size, stdin) != size || sample(input, size))
            return 1;
        av_free(input);
        n++;
    }
    printf("%u writer calls; %u FATE configurations; %u validation errors; %u partial AVIO outputs; %u trace messages\n",
           cases, n, rejections, partial, traces);
    return ferror(stdin);
}
