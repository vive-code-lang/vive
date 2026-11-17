/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include "libavutil/log.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_desc.h"
#include "libavformat/avformat.h"
#include "libavformat/internal.h"

#define COUNT(xs) (sizeof(xs) / sizeof((xs)[0]))

static const AVRational ratios[] = {
    {0, 0}, {0, 1}, {1, 0}, {-4, 3}, {-4,-6}, {2,-3}, {4, 3}, {6, 4},
    {INT_MIN, INT_MIN}, {INT_MAX, INT_MIN}, {1, INT_MAX}, {INT_MAX, 1},
};

static const AVRational rates[] = {
    {0, 0}, {0, 1}, {1, 0}, {-1, 25}, {25,-1}, {1, 1}, {25, 1}, {50, 1},
    {70, 1}, {210, 1}, {211, 1}, {69999, 1000}, {210001, 1000}, {24000, 1001},
    {30000, 1001}, {30, 1}, {21, 1}, {27, 1}, {33, 1},
    {2099999999, 10000000}, {2100000001, 10000000}, {INT_MAX, INT_MAX - 1},
};

static void guesses(void)
{
    FFStream st = { 0 };
    AVFrame frame = { 0 };
    AVCodecParameters par = { 0 };
    AVCodecContext dec = { 0 };
    AVCodecDescriptor desc = { 0 };
    /* The final index on each axis means that the corresponding source is missing. */
    for (unsigned i = 0; i <= COUNT(ratios); i++)
    for (unsigned j = 0; j <= COUNT(ratios); j++)
    for (unsigned k = 0; k <= COUNT(ratios); k++) {
        st.pub.sample_aspect_ratio = ratios[i % COUNT(ratios)];
        par.sample_aspect_ratio = ratios[j % COUNT(ratios)];
        frame.sample_aspect_ratio = ratios[k % COUNT(ratios)];
        st.pub.codecpar = j == COUNT(ratios) ? NULL : &par;
        AVRational r = av_guess_sample_aspect_ratio(NULL, i == COUNT(ratios) ? NULL : &st.pub,
                                                    k == COUNT(ratios) ? NULL : &frame);
        printf("aspect %u/%u/%u -> %d/%d\n", i, j, k, r.num, r.den);
    }
    st.avctx = &dec;
    for (unsigned i = 0; i < COUNT(rates); i++)
    for (unsigned j = 0; j < COUNT(rates); j++)
    for (unsigned k = 0; k < COUNT(rates); k++)
    for (int fields = -1; fields <= 1; fields++) {
        st.pub.r_frame_rate = rates[i];
        st.pub.avg_frame_rate = rates[j];
        dec.framerate = rates[k];
        st.codec_desc = fields < 0 ? NULL : &desc;
        desc.props = fields > 0 ? AV_CODEC_PROP_FIELDS : 0;
        AVRational r = av_guess_frame_rate(NULL, &st.pub, NULL);
        printf("rate %u/%u/%u fields=%d -> %d/%d\n", i, j, k, fields, r.num, r.den);
    }
}

#if FF_API_INTERNAL_TIMING
typedef struct { AVRational base, reported, average, decoder; } Clocks;
static const Clocks clocks[] = {
    {{1,90000}, {50,1}, {25,1}, {25,1}},
    {{1,90000}, {50,1}, {50,1}, {50,1}},
    {{1,500}, {25,1}, {24,1}, {25,1}},
    {{1,501}, {25,1}, {24,1}, {25,1}},
    {{1,1000}, {500,1}, {500,1}, {500,1}},
    {{1,1000}, {499999,1000}, {499999,1000}, {500,1}},
    {{1,1000}, {0,1}, {0,1}, {125,1}},
    {{1,1000}, {0,1}, {0,1}, {121,1}},
    {{1,1000}, {0,1}, {0,1}, {120,1}},
    {{1,1000}, {0,1}, {0,1}, {1,1}},
    {{1,48000}, {30000,1001}, {24000,1001}, {0,0}},
    {{1,48000}, {-25,2}, {-25,2}, {-50,4}},
    {{1,48000}, {25,0}, {0,0}, {25,0}},
    {{0,0}, {0,0}, {0,0}, {0,0}},
    {{INT_MAX,INT_MAX-1}, {INT_MAX, 2}, {INT_MIN,INT_MIN}, {INT_MAX,1}},
    {{-1,INT_MIN}, {INT_MIN,INT_MIN}, {INT_MAX,3}, {-5,-11}},
};
static const char *const muxers[] = {"avi", "AVI", "wav", "mov", "mp4", "3gp", "3g2",
                                     "psp", "ipod", "ismv", "f4v", "MOV", "mov,mp4"};

static void transfer(void)
{
    FFStream in = { 0 }, out = { 0 };
    AVCodecContext dec = { 0 };
    AVCodecDescriptor desc = { 0 };
    AVCodecParameters src = { 0 }, dst = { 0 };
    AVOutputFormat fmt = { 0 };
    in.pub.codecpar = &src;
    out.pub.codecpar = &dst;
    for (unsigned i = 0; i < COUNT(clocks); i++) {
        in.pub.time_base = clocks[i].base;
        in.pub.r_frame_rate = clocks[i].reported;
        in.pub.avg_frame_rate = clocks[i].average;
        dec.framerate = clocks[i].decoder;
        for (unsigned m = 0; m < COUNT(muxers); m++)
        for (unsigned features = 0; features < 32; features++)
        for (int mode = -1; mode <= 3; mode++) {
            fmt.name = muxers[m];
            fmt.flags = features & 1 ? AVFMT_VARIABLE_FPS : 0;
            in.avctx = features & 2 ? &dec : NULL;
            in.codec_desc = features & 4 ? &desc : NULL;
            desc.props = AV_CODEC_PROP_FIELDS;
            src.codec_type = features & 8 ? AVMEDIA_TYPE_AUDIO : AVMEDIA_TYPE_VIDEO;
            dst.codec_tag = features & 16 ? MKTAG('t','m','c','d') : 0;
            out.transferred_mux_tb = (AVRational){ 7, 9 };
            int ret = avformat_transfer_internal_stream_timing_info(&fmt, &out.pub, &in.pub, mode);
            AVRational tb = av_stream_get_codec_timebase(&out.pub);
            printf("transfer clock=%u mux=%s features=%u mode=%d -> %d %d/%d\n",
                   i, fmt.name, features, mode, ret, tb.num, tb.den);
        }
    }
    in.transferred_mux_tb = (AVRational){ 1, 48000 };
    for (unsigned i = 0; i < COUNT(ratios); i++) {
        in.avctx = &dec;
        dec.time_base = ratios[i];
        AVRational tb = av_stream_get_codec_timebase(&in.pub);
        printf("codec %u -> %d/%d\n", i, tb.num, tb.den);
    }
}
#endif

static void log_event(void *ctx, int level, const char *fmt, va_list args)
{
    printf("log %d ", level);
    vprintf(fmt, args);
}

static void pts(void)
{
    static const unsigned terms[] = { 0, 1, 2, 3, 1000, 1001, 90000, INT_MAX - 1,
                                      INT_MAX, (unsigned)INT_MAX + 1, UINT_MAX - 1, UINT_MAX };
    FFStream st = { 0 };
    AVCodecContext dec = { 0 };
    st.pub.index = 19;
    for (unsigned i = 0; i < COUNT(terms); i++)
    for (unsigned j = 0; j < COUNT(terms); j++)
    for (unsigned has_ctx = 0; has_ctx < 2; has_ctx++) {
        st.avctx = has_ctx ? &dec : NULL;
        st.pub.time_base = dec.pkt_timebase = (AVRational){ 17, 53 };
        st.pub.pts_wrap_bits = 7;
        printf("pts %u/%u ctx=%u\n", terms[i], terms[j], has_ctx);
        avpriv_set_pts_info(&st.pub, 33, terms[i], terms[j]);
        printf("result %d/%d %d/%d wrap=%d\n", st.pub.time_base.num, st.pub.time_base.den,
               dec.pkt_timebase.num, dec.pkt_timebase.den, st.pub.pts_wrap_bits);
    }
}

int main(void)
{
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(log_event);
    guesses();
#if FF_API_INTERNAL_TIMING
    transfer();
#endif
    pts();
    return 0;
}
