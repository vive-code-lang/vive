/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/dovi_meta.h"
#include "libavutil/opt.h"

static FILE *bytes;
static unsigned sent, received, rejected, released;

static void release_input(void *unused, uint8_t *data)
{
    av_free(data);
    released++;
}

static void record(const uint8_t *data, size_t n)
{
    printf(" %zu", n);
    if (n)
        assert(fwrite(data, 1, n, bytes) == n);
}

static AVBSFContext *open_filter(const char *name, enum AVCodecID id, int profile)
{
    AVBSFContext *ctx = NULL;
    assert(!av_bsf_list_parse_str(name, &ctx));
    ctx->time_base_in = (AVRational){ 1, 90000 };
    ctx->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    ctx->par_in->codec_id = id;
    ctx->par_in->width = 640;
    ctx->par_in->height = 481;
    ctx->par_in->format = AV_PIX_FMT_YUV420P10;
    ctx->par_in->color_space = AVCOL_SPC_BT709;
    ctx->par_in->color_primaries = AVCOL_PRI_BT709;
    ctx->par_in->color_trc = AVCOL_TRC_BT709;
    if (profile) {
        size_t size;
        AVDOVIDecoderConfigurationRecord *cfg = av_dovi_alloc(&size);
        assert(cfg);
        cfg->dv_profile = profile;
        cfg->dv_md_compression = AV_DOVI_COMPRESSION_EXTENDED;
        assert(av_packet_side_data_add(&ctx->par_in->coded_side_data,
            &ctx->par_in->nb_coded_side_data, AV_PKT_DATA_DOVI_CONF, cfg, size, 0));
    }
    printf("open %s %d %d\n", name, id, profile);
    return ctx;
}

static int init(AVBSFContext *ctx, int expected)
{
    int rc = av_bsf_init(ctx);
    printf("init %d %d", rc, ctx->par_out->codec_id);
    assert(rc == expected);
    for (int i = 0; i < ctx->par_out->nb_coded_side_data; i++) {
        const AVPacketSideData *sd = &ctx->par_out->coded_side_data[i];
        if (sd->type == AV_PKT_DATA_DOVI_CONF) {
            const AVDOVIDecoderConfigurationRecord *cfg = (const void *)sd->data;
            printf(" config=%d/%d/%d", cfg->dv_profile, cfg->dv_level, cfg->dv_md_compression);
        }
    }
    record(ctx->par_out->extradata, ctx->par_out->extradata_size);
    puts("");
    return rc;
}

static AVPacket *receive(AVBSFContext *ctx, int expected)
{
    AVPacket *out = av_packet_alloc();
    assert(out);
    int rc = av_bsf_receive_packet(ctx, out);
    printf("receive %d", rc);
    if (rc != expected) {
        fprintf(stderr, "packet %u, expected %d, got %d\n", sent, expected, rc);
        exit(1);
    }
    if (rc < 0) {
        assert(!out->size && !out->buf && !out->side_data_elems);
        av_packet_free(&out);
        if (rc != AVERROR(EAGAIN) && rc != AVERROR_EOF)
            rejected++;
    } else {
        received++;
        printf(" pts=%"PRId64" dts=%"PRId64" pos=%"PRId64" duration=%"PRId64
               " flags=%d stream=%d sides=%d", out->pts, out->dts, out->pos, out->duration,
               out->flags, out->stream_index, out->side_data_elems);
        for (int i = 0; i < out->side_data_elems; i++) {
            printf(" type=%d", out->side_data[i].type);
            record(out->side_data[i].data, out->side_data[i].size);
        }
        record(out->data, out->size);
    }
    puts("");
    return out;
}

static void packet(AVBSFContext *ctx, const uint8_t *data, int n, int key,
                   int expected, const uint8_t *extra, int extra_size)
{
    AVPacket *in = av_packet_alloc();
    assert(in);
    uint8_t *base = av_mallocz(n + 3 + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(base);
    in->buf = av_buffer_create(base, n + 3 + AV_INPUT_BUFFER_PADDING_SIZE, release_input, NULL, 0);
    assert(in->buf);
    in->data = base + 3;
    in->size = n;
    if (n)
        memcpy(in->data, data, n);
    in->pts = 100 + ++sent;
    in->dts = 70 + sent;
    in->duration = 11;
    in->pos = 810 + sent;
    in->stream_index = 3;
    in->flags = key ? AV_PKT_FLAG_KEY : 0;
    uint8_t *side = av_packet_new_side_data(in, AV_PKT_DATA_STRINGS_METADATA, 3);
    assert(side);
    memcpy(side, "x\0z", 3);
    if (extra) {
        side = av_packet_new_side_data(in, AV_PKT_DATA_NEW_EXTRADATA, extra_size);
        assert(side);
        memcpy(side, extra, extra_size);
    }
    assert(!av_bsf_send_packet(ctx, in));
    assert(!in->buf && !in->data && !in->side_data_elems);
    av_packet_free(&in);
    AVPacket *out = receive(ctx, expected);
    av_packet_free(&out);
    receive(ctx, AVERROR(EAGAIN));
}

static void finish(AVBSFContext **ctx)
{
    assert(!av_bsf_send_packet(*ctx, NULL));
    receive(*ctx, AVERROR_EOF);
    av_bsf_flush(*ctx);
    receive(*ctx, AVERROR(EAGAIN));
    av_bsf_free(ctx);
    assert(!*ctx);
}

static void dovi(void)
{
    /* Profile 8 RPU with three identity polynomial curves and level 1 display
     * metadata. The equivalent profile 10 fixture uses the T.35 EMDF wrapper. */
    static const uint8_t hevc[] = {
        0x00,0x00,0x01,0x46,0x01,0x50,0x00,0x00,0x01,0x7c,0x01,0x19,0x08,0x09,0x08,0x40,
        0xe0,0xd9,0x41,0xbc,0x00,0xff,0xe0,0x07,0xff,0x00,0x3f,0xff,0x40,0x00,0x80,0x01,
        0xa0,0x00,0x40,0x00,0xd0,0x00,0x20,0x00,0x72,0x56,0x70,0x00,0x03,0x99,0x62,0x56,
        0x70,0x6d,0xa1,0x11,0xf2,0x56,0x74,0x3d,0xc0,0x00,0x00,0x40,0x00,0x00,0x03,0x02,
        0x00,0x00,0x03,0x00,0x02,0x00,0x00,0x03,0x00,0x01,0x6d,0x52,0x5e,0x60,0x34,0x50,
        0xa0,0x82,0xfe,0x00,0x61,0x90,0x00,0x00,0x2a,0x73,0xd5,0x99,0x99,0xa3,0xdf,0xb0,
        0x0e,0x40,0x01,0x51,0xcb,0x47,0x02,0x07,0xd0,0x00,0x15,0x20,0x30,0x08,0x00,0x00,
        0x03,0x00,0x00,0x03,0x00,0x9a,0x2a,0x6f,0x7f,0x80 };
    static const uint8_t av1[] = {
        0x12,0x00,0x2a,0x79,0x04,0xb5,0x00,0x3b,0x00,0x00,0x08,0x00,0x37,0xcd,0x08,0x2d,
        0x20,0x80,0x90,0x84,0x0e,0x0d,0x94,0x1b,0xc0,0x0f,0xfe,0x00,0x7f,0xf0,0x03,0xff,
        0xf4,0x00,0x08,0x00,0x1a,0x00,0x04,0x00,0x0d,0x00,0x02,0x00,0x07,0x25,0x67,0x00,
        0x00,0x39,0x96,0x25,0x67,0x06,0xda,0x11,0x1f,0x25,0x67,0x43,0xdc,0x00,0x00,0x04,
        0x00,0x00,0x00,0x20,0x00,0x00,0x00,0x20,0x00,0x00,0x00,0x16,0xd5,0x25,0xe6,0x03,
        0x45,0x0a,0x08,0x2f,0xe0,0x06,0x19,0x00,0x00,0x02,0xa7,0x3d,0x59,0x99,0x9a,0x3d,
        0xfb,0x00,0xe4,0x00,0x15,0x1c,0xb4,0x70,0x20,0x7d,0x00,0x01,0x52,0x03,0x00,0x80,
        0x00,0x00,0x00,0x00,0x09,0xa2,0xa6,0xf7,0xf8,0x00,0x20,0x07,0x80 };
    static const uint8_t enh[] = {0,0,1,0x46,1,0x50,0,0,1,0x7e,1,0xa5};
    static const uint8_t short_hevc[] = {0,0,1,0x7c,1,0x19,1};
    static const uint8_t short_av1[] = {0x2a,9,4,0xb5,0,0x3b,0,0,8,0,0x80};
    for (int codec = 0; codec < 2; codec++) {
        int id = codec ? AV_CODEC_ID_AV1 : AV_CODEC_ID_HEVC;
        const uint8_t *valid = codec ? av1 : hevc;
        int n = codec ? sizeof(av1) : sizeof(hevc);
        int profile = codec ? 10 : 8;
        for (int strip = 0; strip < 2; strip++) {
            AVBSFContext *ctx = open_filter(strip ? "dovi_rpu=strip=1" : "dovi_rpu", id, profile);
            init(ctx, 0);
            receive(ctx, AVERROR(EAGAIN));
            packet(ctx, valid, n, 1, 0, NULL, 0);
            packet(ctx, valid, n, 0, 0, NULL, 0);
            packet(ctx, valid, n, 0, 0, valid, n);
            if (!strip)
                packet(ctx, codec ? short_av1 : short_hevc,
                       codec ? sizeof(short_av1) : sizeof(short_hevc), 1, AVERROR_INVALIDDATA, NULL, 0);
            if (!codec)
                packet(ctx, enh, sizeof(enh), 1, 0, NULL, 0);
            else {
                uint8_t other[sizeof(av1)];
                memcpy(other, av1, sizeof(av1));
                other[7] = 0x3c;
                packet(ctx, other, sizeof(other), 0, 0, NULL, 0);
            }
            packet(ctx, valid, n, 1, 0, NULL, 0);
            finish(&ctx);
        }
        for (int mode = 0; mode < 2; mode++) {
            AVBSFContext *with_extra = open_filter(mode ? "dovi_rpu=compression=extended"
                                                        : "dovi_rpu=compression=none", id, profile);
            with_extra->par_in->extradata = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
            assert(with_extra->par_in->extradata);
            memcpy(with_extra->par_in->extradata, valid, n);
            with_extra->par_in->extradata_size = n;
            init(with_extra, 0);
            packet(with_extra, valid, n, 1, 0, NULL, 0);
            packet(with_extra, valid, n, 0, 0, NULL, 0);
            finish(&with_extra);
        }
        AVBSFContext *ctx = open_filter("dovi_rpu", id, 0);
        init(ctx, 0);
        packet(ctx, valid, n, 1, 0, NULL, 0);
        finish(&ctx);
    }
    AVBSFContext *ctx = open_filter("dovi_rpu=compression=2", AV_CODEC_ID_HEVC, 8);
    init(ctx, AVERROR(EINVAL));
    av_bsf_free(&ctx);
    ctx = open_filter("dovi_rpu", AV_CODEC_ID_HEVC, 5);
    init(ctx, AVERROR(EINVAL));
    av_bsf_free(&ctx);
}

static void lcevc(void)
{
    static const uint8_t access[] = {0,0,1,0x7a,1,0x81,0x02,0,0,3,0,0x26,0xaa,0x80};
    static const uint8_t filler[] = {0,0,1,0x78,1,0x26,0xaa,0x80};
    static const uint8_t bad[] = {0,0,1,0x7a,1,0xc6,0x80};
    static const char *options[] = {"", "=delete_filler=1", "=overscan_appropriate_flag=0",
        "=video_format=0", "=video_full_range_flag=1", "=colour_primaries=255",
        "=transfer_characteristics=16", "=matrix_coefficients=9", "=chroma_sample_loc_type=5",
        "=overscan_appropriate_flag=1:video_format=2:video_full_range_flag=0:colour_primaries=1:transfer_characteristics=16:matrix_coefficients=9:chroma_sample_loc_type=2:delete_filler=1"};
    for (int i = 0; i < sizeof(options)/sizeof(*options); i++) {
        char filter[256];
        snprintf(filter, sizeof(filter), "lcevc_metadata%s", options[i]);
        AVBSFContext *ctx = open_filter(filter, AV_CODEC_ID_LCEVC, 0);
        init(ctx, 0);
        packet(ctx, access, sizeof(access), 1, 0, NULL, 0);
        packet(ctx, access, sizeof(access), 0, 0, access, sizeof(access));
        packet(ctx, filler, sizeof(filler), 1, 0, NULL, 0);
        packet(ctx, bad, sizeof(bad), 0, AVERROR_INVALIDDATA, NULL, 0);
        packet(ctx, access, sizeof(access), 1, 0, NULL, 0);
        finish(&ctx);
    }
}

static void media100(void)
{
    uint8_t data[1600], extra[] = {9, 1, 7};
    const int lengths[] = {0,1,7,11,515,516,523,524,529,1060,1600};
    for (int i = 0; i < sizeof(data); i++)
        data[i] = (uint8_t)(i * 17 + 31);
    AVBSFContext *ctx = open_filter("media100_to_mjpegb", AV_CODEC_ID_MEDIA100, 0);
    init(ctx, 0);
    assert(ctx->par_out->codec_id == AV_CODEC_ID_MJPEGB);
    for (int i = 0; i < sizeof(lengths)/sizeof(*lengths); i++)
        packet(ctx, data, lengths[i], i & 1, 0, extra, sizeof(extra));
    for (int i = 524; i < 561; i++) {
        uint8_t sample[sizeof(data)];
        memcpy(sample, data, sizeof(data));
        memcpy(sample+i, "\0\0\0\1", 4);
        packet(ctx, sample, sizeof(sample), 0, 0, NULL, 0);
    }
    finish(&ctx);
    ctx = open_filter("media100_to_mjpegb", AV_CODEC_ID_MEDIA100, 0);
    ctx->par_in->width = 65537;
    ctx->par_in->height = -3;
    init(ctx, 0);
    packet(ctx, data, sizeof(data), 0, 0, NULL, 0);
    finish(&ctx);
}

int main(int argc, char **argv)
{
    assert(argc == 2);
    bytes = fopen(argv[1], "wb");
    assert(bytes);
    av_log_set_level(AV_LOG_QUIET);
    dovi();
    lcevc();
    media100();
    assert(sent == received + rejected && sent == released);
    printf("inputs=%u outputs=%u rejections=%u releases=%u\n", sent, received, rejected, released);
    return fclose(bytes) != 0;
}
