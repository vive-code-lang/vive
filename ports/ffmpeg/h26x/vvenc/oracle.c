/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The two builds include this boundary before their own libvvenc.c. All
 * VVenC types and configuration defaults come from the installed library. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <vvenc/vvenc.h>
#include <vvenc/vvencCfg.h>
#include <vvenc/version.h>
#include "libavcodec/encode.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"

enum Failure {
    SUCCESS, CANNOT_CREATE, CANNOT_OPEN, CANNOT_PASS, NO_UNIT, NO_PAYLOAD,
    NO_HEADERS, EMPTY_HEADERS, NO_EXTRADATA, ENCODE_ERROR, PACKET_ERROR, CLOSE_ERROR
};

static struct {
    enum Failure failure;
    int n, cts_valid, dts_valid, key, done, encode_calls, buffer_calls;
    int64_t cts, dts;
    const AVFrame *expected_frame;
    unsigned char encoder;
    vvenc_config config;
    vvencAccessUnit unit;
    uint8_t payload[64], packet[64];
} boundary;

static vvencEncoder *handle(void)
{
    return (vvencEncoder *)&boundary.encoder;
}

static vvencEncoder *create_encoder(void)
{
    puts("create");
    return boundary.failure == CANNOT_CREATE ? NULL : handle();
}

static int open_encoder(vvencEncoder *enc, vvenc_config *cfg)
{
    av_assert0(enc == handle());
    boundary.config = *cfg;
    printf("open %d/%d log=%d gop=%d/%d/%d br=%d pass=%d/%d color=%d,%d,%d,%d vui=%d,%d\n",
           cfg->m_FrameRate, cfg->m_FrameScale, cfg->m_verbosity, cfg->m_GOPSize,
           cfg->m_IntraPeriod, cfg->m_IntraPeriodSec, cfg->m_RCTargetBitrate,
           cfg->m_RCNumPasses, cfg->m_RCPass, cfg->m_colourPrimaries, cfg->m_matrixCoefficients,
           cfg->m_transferCharacteristics, cfg->m_HdrMode, cfg->m_vuiParametersPresent,
           cfg->m_colourDescriptionPresent);
    return boundary.failure == CANNOT_OPEN ? -7 : 0;
}

static int get_config(vvencEncoder *enc, vvenc_config *cfg)
{
    av_assert0(enc == handle());
    *cfg = boundary.config;
    puts("get-config");
    return 0;
}

static const char *last_error(vvencEncoder *enc)
{
    av_assert0(enc == handle());
    return "injected failure";
}

static int init_pass(vvencEncoder *enc, int pass, const char *filename)
{
    av_assert0(enc == handle());
    printf("init-pass %d %s\n", pass, filename);
    return boundary.failure == CANNOT_PASS ? -11 : 0;
}

static vvencAccessUnit *allocate_unit(void)
{
    puts("allocate-unit");
    return boundary.failure == NO_UNIT ? NULL : &boundary.unit;
}

static void allocate_payload(vvencAccessUnit *au, int bytes)
{
    av_assert0(au == &boundary.unit);
    printf("allocate-payload %d\n", bytes);
    au->payload = boundary.failure == NO_PAYLOAD ? NULL : boundary.payload;
}

static int get_headers(vvencEncoder *enc, vvencAccessUnit *au)
{
    av_assert0(enc == handle() && au == &boundary.unit);
    puts("get-headers");
    au->payloadUsedSize = boundary.failure == EMPTY_HEADERS ? 0 : 11;
    return boundary.failure == NO_HEADERS ? -17 : 0;
}

static void *zero_alloc(size_t n)
{
    printf("allocate-extradata %zu\n", n);
    return boundary.failure == NO_EXTRADATA ? NULL : av_mallocz(n);
}

static int encode(vvencEncoder *enc, vvencYUVBuffer *yuv, vvencAccessUnit *au, bool *done)
{
    const AVFrame *frame = boundary.expected_frame;
    av_assert0(enc == handle() && au == &boundary.unit && !!yuv == !!frame);
    boundary.encode_calls++;
    if (yuv) {
        printf("submit pts=%" PRId64 " valid=%u", (int64_t)yuv->cts, yuv->ctsValid);
        for (unsigned i = 0; i < 3; i++) {
            /* The encoder must receive the caller's actual planes, including
             * their addressing convention for bottom-up images. */
            av_assert0((const uint8_t *)yuv->planes[i].ptr == frame->data[i]);
            printf(" %dx%d@%d", yuv->planes[i].width, yuv->planes[i].height,
                   yuv->planes[i].stride);
        }
        putchar('\n');
    } else {
        puts("drain");
    }
    au->payloadUsedSize = boundary.n;
    au->cts = boundary.cts; au->dts = boundary.dts;
    au->ctsValid = boundary.cts_valid; au->dtsValid = boundary.dts_valid;
    au->rap = boundary.key;
    *done = boundary.done;
    return boundary.failure == ENCODE_ERROR ? -23 : 0;
}

static int encode_buffer(AVCodecContext *av, AVPacket *pkt, int64_t n, int flags)
{
    av_assert0(n >= 0 && n <= sizeof(boundary.packet) - 16);
    printf("request-packet %" PRId64 " %d\n", n, flags);
    boundary.buffer_calls++;
    if (boundary.failure == PACKET_ERROR) return AVERROR(ENOSPC);
    pkt->data = boundary.packet + 8;
    pkt->size = n;
    return 0;
}

static void free_unit(vvencAccessUnit *au, bool payload)
{
    av_assert0(au == &boundary.unit);
    printf("free-unit payload=%u\n", payload);
}

static int print_summary(vvencEncoder *enc)
{
    av_assert0(enc == handle());
    puts("print-summary");
    return 0;
}

static int close_encoder(vvencEncoder *enc)
{
    av_assert0(enc == handle());
    puts("close");
    return boundary.failure == CLOSE_ERROR ? -31 : 0;
}

#define vvenc_encoder_create          create_encoder
#define vvenc_encoder_open            open_encoder
#define vvenc_get_config              get_config
#define vvenc_get_last_error          last_error
#define vvenc_init_pass               init_pass
#define vvenc_accessUnit_alloc        allocate_unit
#define vvenc_accessUnit_alloc_payload allocate_payload
#define vvenc_get_headers             get_headers
#define av_mallocz                    zero_alloc
#define vvenc_encode                  encode
#define ff_get_encode_buffer          encode_buffer
#define vvenc_accessUnit_free         free_unit
#define vvenc_print_summary           print_summary
#define vvenc_encoder_close           close_encoder
