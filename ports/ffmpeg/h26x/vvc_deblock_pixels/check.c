/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/vvc/dsp.h"
#include "libavformat/avformat.h"

__typeof__(ff_vvc_dsp_init) stock_vvc_dsp_init;
extern uint64_t vvc_filter_calls[3][3][2];

enum { W = 32, H = 32 };
typedef union Plane { uint8_t bytes[2 * W * H]; uint16_t words[W * H]; } Plane;
static uint32_t seed = 0x6a412b;
static uint32_t random_word(void)
{
    seed = seed * 1664525u + 1013904223u;
    return seed;
}

static void fill(Plane *p, int depth, int direction, int style)
{
    int scale = 1 << (depth - 8);
    memset(p, 0x96, sizeof(*p));
    for (int y = 0; y < H; y++) for (int x = 0; x < W; x++) {
        int perp = (direction ? x : y) - 16, along = direction ? y : x;
        int q = perp >= 0, noise = random_word() >> 24;
        int levels[] = { 49 + q, 49 + 16*q, 40 + 4*perp + 5*q,
                         58 + q * 10 + (noise & 7), (perp & 1) ? 250 : 5,
                         150 + (perp == -3 || perp == 2 ? 8 : 0) + (along & 3),
                         32 + 12*q + (perp <= -4 ? 19 : 0), 115 + (noise%37), noise };
        int v = levels[style] * scale + (style == 3 ? noise % scale : 0);
        if (depth == 8) p->bytes[y * W + x] = v;
        else p->words[y * W + x] = v;
    }
}

static void calls(void)
{
    for (int d = 0; d < 3; d++) {
        printf("%d-bit checked calls (H/V):", 8+2*d);
        for (int kind = 0; kind < 3; kind++)
            printf(" %"PRIu64"/%"PRIu64, vvc_filter_calls[d][kind][0], vvc_filter_calls[d][kind][1]);
        puts("");
    }
}

static int kernels(void)
{
    static const uint8_t lengths[] = {0,1,2,3,5,7};
    unsigned cases = 0, changed[2] = {0}, ladf = 0;
    const int cpu = av_get_cpu_flags();
    for (int native = 0; native < 2; native++) {
        av_force_cpu_flags(native ? cpu : 0);
        for (int depth = 8; depth <= 12; depth += 2) {
            VVCDSPContext stock = {0}, vive = {0};
            stock_vvc_dsp_init(&stock,depth);
            ff_vvc_dsp_init(&vive,depth);
            const int bytes = 1 + (depth > 8);
            for (int direction = 0; direction < 2; direction++) for (int sign = -1; sign <= 1; sign += 2)
                for (int style = 0; style < 9; style++) for (int t = 0; t < 36; t++) {
                    const int stride = sign * W * bytes, off = (16 * W + 16) * bytes;
                    Plane original, a, b;
                    fill(&original,depth,direction,style);
                    int l = stock.lf.ladf_level[direction](original.bytes+off,stride);
                    int v = vive.lf.ladf_level[direction](original.bytes+off,stride);
                    if (l != v) return 1;
                    ladf++;
                    for (int chroma = 0; chroma < 2; chroma++) for (int mode = 0; mode < 2; mode++) {
                        int32_t beta[4],tc[4];
                        uint8_t p[4],q[4],np[4],nq[4];
                        for (int i = 0; i < 4; i++) {
                            static const uint8_t c_len[] = {0,1,3};
                            p[i] = chroma ? c_len[(t+i)%3] : lengths[(t+i)%6];
                            q[i] = chroma ? c_len[(t/3+i)%3] : lengths[(t/6+i)%6];
                            beta[i] = (i+t)%5 == 0 ? 12 : 40 + 10*(t%7);
                            tc[i] = (i+t)%5 == 0 ? 0 : 6 + 4*(t%13);
                            np[i] = (t+3*i+style)%5 == 0; nq[i] = (t+i+style)%6 == 0;
                        }
                        a = original; b = original;
                        (chroma ? stock.lf.filter_chroma[direction] : stock.lf.filter_luma[direction])(
                            a.bytes+off,stride,beta,tc,np,nq,p,q,mode);
                        (chroma ? vive.lf.filter_chroma[direction] : vive.lf.filter_luma[direction])(
                            b.bytes+off,stride,beta,tc,np,nq,p,q,mode);
                        if (memcmp(&a,&b,sizeof(a))) {
                            fprintf(stderr,"depth %d dir %d sign %d style %d lengths %d/%d chroma %d mode %d\n",
                                    depth,direction,sign,style,p[0],q[0],chroma,mode);
                            return 1;
                        }
                        changed[chroma] += memcmp(&b,&original,sizeof(b)) != 0;
                        cases++;
                    }
                }
        }
    }
    printf("%u whole guarded deblock planes (changed %u luma / %u chroma), %u LADF comparisons\n",
           cases,changed[0],changed[1],ladf);
    calls();
    for (int d = 0; d < 3; d++) for (int slot = 0; slot < 3; slot++) for (int dir = 0; dir < 2; dir++)
        if (!vvc_filter_calls[d][slot][dir]) return 2;
    return 0;
}

static int stream(const char *path)
{
    AVFormatContext *in = NULL;
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_VVC);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    int frames = 0, ret;
    if (!ctx || !pkt || !frame || avformat_open_input(&in,path,NULL,NULL) < 0) return 2;
    ctx->thread_count = 1;
    if (avcodec_open2(ctx,codec,NULL) < 0) return 2;
    while (av_read_frame(in,pkt) >= 0) {
        ret = avcodec_send_packet(ctx,pkt); av_packet_unref(pkt);
        if (ret < 0) return 3;
        while ((ret=avcodec_receive_frame(ctx,frame)) >= 0) { frames++; av_frame_unref(frame); }
        if (ret != AVERROR(EAGAIN) && ret != AVERROR_EOF) return 4;
    }
    if (avcodec_send_packet(ctx,NULL) < 0) return 5;
    while ((ret=avcodec_receive_frame(ctx,frame)) >= 0) { frames++; av_frame_unref(frame); }
    printf("%s: %d decoded frames\n",path,frames);
    av_frame_free(&frame); av_packet_free(&pkt); avcodec_free_context(&ctx); avformat_close_input(&in);
    return ret == AVERROR_EOF ? 0 : 6;
}

int main(int argc, char **argv)
{
    if (argc == 1) return kernels();
    const int ladf = !strcmp(argv[1], "--expect-ladf");
    for (int i = 1 + ladf; i < argc; i++) {
        int ret = stream(argv[i]);
        if (ret) return ret;
    }
    calls();
    if (ladf) {
        for (int dir = 0; dir < 2; dir++)
            if (!(vvc_filter_calls[0][2][dir] || vvc_filter_calls[1][2][dir] || vvc_filter_calls[2][2][dir]))
                return 7;
    }
    return 0;
}
