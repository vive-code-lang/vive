/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Run the pinned encoder callback and the generated Surface callback against
 * the same observable codec stages, preserving the real private structures. */
#include "libavutil/internal.h"
#include "libavcodec/flacenc.c"

enum Scenario { NORMAL, SHORT, OVERSIZE, MODEL_FAIL, BOTH_FAIL, ALLOC_FAIL,
                DIGEST_FAIL, RETRY_FLUSH, PREPARE_FAIL, WRITE_FAIL };
static enum Scenario scenario;
static int attempt;
static int predicted;
static FlacEncodeContext *state;
static uint8_t side_data[FLAC_STREAMINFO_SIZE];

static void observe_init(FlacEncodeContext *s, int samples)
{
    printf(" prepare=%d", s->max_framesize);
    s->frame.blocksize = samples;
    s->frame.verbatim_only = 0;
}

static int observe_model(FlacEncodeContext *s)
{
    int retry = s->frame.verbatim_only;
    printf(" model=%d", retry);
    if (scenario == BOTH_FAIL)
        return retry ? -52 : -51;
    if (!retry && scenario == MODEL_FAIL)
        return -51;
    if (!retry && scenario == OVERSIZE)
        return s->max_framesize + 1;
    return predicted;
}

static int observe_reserve(AVPacket *p, int bytes)
{
    printf(" reserve=%d", bytes);
    if (scenario == ALLOC_FAIL)
        return AVERROR(ENOMEM);
    p->size = bytes;
    return 0;
}

static int observe_write(void)
{
    printf(" write");
    return scenario == WRITE_FAIL ? -53 : predicted - 3;
}

static int observe_account(FlacEncodeContext *s)
{
    printf(" md5=%"PRIu32",%"PRIu64, s->frame_count, s->sample_count);
    return scenario == DIGEST_FAIL ? AVERROR(ENOMEM) : 0;
}

static int64_t observe_duration(int samples)
{
    printf(" clock");
    return samples * 3;
}

static void observe_publish(AVPacket *p, int size)
{
    p->size = size;
    printf(" publish=%d,%d,%d,%"PRId64, size, state->min_framesize,
           state->max_encoded_framesize, state->next_pts);
}

static void observe_streaminfo(FlacEncodeContext *s, uint8_t *extradata)
{
    printf(" streaminfo=%d", s->max_framesize);
    memset(extradata, s->max_framesize, FLAC_STREAMINFO_SIZE);
}

static uint8_t *observe_attach(void)
{
    printf(" attach");
    return scenario == RETRY_FLUSH && !attempt ? NULL : side_data;
}

#define init_frame observe_init
#define copy_samples(s, p) ((void)0)
#define channel_decorrelation(s) ((void)0)
#define remove_wasted_bits(s) ((void)0)
#define vive_flac_prepare(s, f) (scenario == PREPARE_FAIL ? -54 : 0)
#define encode_frame observe_model
#define ff_get_encode_buffer(a, p, n, flags) observe_reserve(p, n)
#define write_frame(s, p) observe_write()
#define update_md5_sum(s, pcm) observe_account(s)
#define ff_samples_to_time_base(a, n) observe_duration(n)
#define av_shrink_packet observe_publish
#define av_md5_final(c, sum) printf(" finish")
#define write_streaminfo observe_streaminfo
#define av_packet_new_side_data(pkt, type, size) observe_attach()
#define av_log(ctx, level, ...) do { printf(" log="); printf(__VA_ARGS__); } while (0)

#define flac_encode_frame observe_stock
#include "stock_frame.inc"
#undef flac_encode_frame
#define flac_encode_frame observe_surface
#define VIVE_FLAC_ENCODE_FRAME_IMPLEMENTATION
#include "frame_bridge.h"

static int digest_layouts(void)
{
    const uint8_t little[] = { 0x08, 0x91, 0x43, 0xe7, 0xfc, 0x1c, 0x84, 0x02 };
    uint8_t src[8], scratch[8], expected[8];
    for (int depth = 16; depth <= 32; depth += 8) {
        int width = depth == 16 ? 2 : 4;
        for (int big = 0; big < 2; ++big) {
            uint64_t request, used, copied;
            int n = 0;
            for (int i = 0; i < sizeof(src); ++i) {
                src[big ? i ^ (width - 1) : i] = little[i];
                if (depth != 24 || i % width)
                    expected[n++] = little[i];
            }
            av_assert0(vive_flac_enc_digest(src, sizeof(src), NULL, 0, depth, big,
                                            &request, &used, &copied));
            av_assert0(request == (big || depth > 16 ? n : 0));
            if (request) {
                av_assert0(used == 0 && copied == 0);
                av_assert0(vive_flac_enc_digest(src, sizeof(src), scratch, request, depth, big,
                                                &request, &used, &copied));
            }
            av_assert0(!request && used == n && copied == (big || depth == 24));
            av_assert0(!memcmp(copied ? scratch : src, expected, n));
        }
    }
    return 0;
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "digest"))
        return digest_layouts();
    int checked = argc == 2 && !strcmp(argv[1], "surface");
    static FlacEncodeContext s;
    AVCodecContext ctx = { .priv_data = &s, .bits_per_raw_sample = 24 };
    uint8_t metadata[FLAC_STREAMINFO_SIZE];
    ctx.extradata = metadata;
    ctx.extradata_size = sizeof(metadata);
    state = &s;

    for (scenario = NORMAL; scenario <= (checked ? WRITE_FAIL : RETRY_FLUSH); ++scenario) {
        s.avctx = &ctx;
        s.channels = 2;
        s.frame.blocksize = 32;
        s.max_framesize = 600;
        s.min_framesize = 101;
        s.max_encoded_framesize = 132;
        s.frame_count = UINT32_MAX;
        s.sample_count = UINT64_C(1) << 40;
        s.next_pts = -7;
        s.flushed = 0;
        memset(side_data, 0, sizeof(side_data));
        memset(metadata, 0, sizeof(metadata));
        for (attempt = 0; attempt < (scenario == RETRY_FLUSH ? 3 : 1); ++attempt) {
            AVFrame f = { .nb_samples = scenario == SHORT ? 11 : 32, .pts = -137 };
            AVPacket p = { .pts = AV_NOPTS_VALUE };
            int got = 0, status;
            predicted = scenario == SHORT ? 58 : 150;
            printf("case %d.%d", scenario, attempt);
            status = (checked ? observe_surface : observe_stock)(
                &ctx, &p, scenario == RETRY_FLUSH ? NULL : &f, &got);
            printf(" -> %d,%d; frames=%"PRIu32" samples=%"PRIu64" min=%d max=%d"
                   " size=%d pts=%"PRId64" next=%"PRId64" flushed=%d metadata=%02x\n",
                   status, got, s.frame_count, s.sample_count, s.min_framesize,
                   s.max_encoded_framesize, p.size, p.pts, s.next_pts, s.flushed, side_data[0]);
        }
    }
    return 0;
}
