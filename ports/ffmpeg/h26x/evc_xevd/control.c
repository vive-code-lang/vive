/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Run the registered callback against chosen SDK, allocation and IO outcomes. */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include <xevd.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/decode.h"
#include "libavutil/intreadwrite.h"

enum Scenario {
    NORMAL, OPEN_FAIL, ALLOC_INPUT_FAIL, ALLOC_AU_FAIL, ACQUIRE_FAIL,
    INFO_FAIL, ZERO_LENGTH, BITSTREAM_FAIL, WIDTH_FAIL, HEIGHT_FAIL,
    DISPLAY_WIDTH_FAIL, DISPLAY_HEIGHT_FAIL, COLOR_FAIL, BAD_COLOR, DELAY_FAIL,
    NEED_RESIZE, RESIZE_FAIL, BUFFER_FAIL, PROP_FAIL, BAD_IMAGE_COLOR,
    MISSING_ATTACHMENT, PULL_FAIL, DELAYED, MISSING_IMAGE, DRAIN_FAIL,
    DRAIN_EMPTY, PARTIAL_READ, NO_FRAME, GRAY_FORMAT, Y422_FORMAT, Y444_FORMAT,
    SCENARIOS
};
static struct {
    enum Scenario scenario;
    unsigned orientation, allocated, submitted, pulls;
    int delivered;
    AVPacket *packets[8], *attachment;
    XEVD_IMGB image;
    uint8_t source[3][512], target[3][512];
} c;

static XEVD create_decoder(XEVD_CDSC *cfg, int *err)
{
    printf("open threads %d\n", cfg->threads);
    return c.scenario == OPEN_FAIL ? NULL : &c;
}
static void delete_decoder(XEVD id) { puts("delete"); }
static AVPacket *new_packet(void)
{
    unsigned i = c.allocated++;
    if ((!i && c.scenario == ALLOC_INPUT_FAIL) || (i == 1 && c.scenario == ALLOC_AU_FAIL))
        return NULL;
    return c.packets[i] = av_packet_alloc();
}
static void release_packet(AVPacket **pkt)
{
    if (*pkt) {
        for (unsigned i = 0; i < c.allocated; i++)
            if (c.packets[i] == *pkt) {
                printf("free packet %u\n", i);
                c.packets[i] = NULL;
                break;
            }
        av_packet_free(pkt);
    }
}
static int get_packet(AVCodecContext *ctx, AVPacket *pkt)
{
    static const uint8_t au[] = { 0,0,0,3,24,11,12, 0,0,0,2,1,17 };
    if (c.scenario == ACQUIRE_FAIL)
        return AVERROR(EIO);
    if (c.submitted++)
        return AVERROR_EOF;
    if (av_new_packet(pkt, sizeof(au)) < 0)
        return AVERROR(ENOMEM);
    memcpy(pkt->data, au, sizeof(au));
    pkt->dts = 31;
    return 0;
}
static int read_info(void *buf, int size, int annexb, XEVD_INFO *info)
{
    info->nalu_len = c.scenario == ZERO_LENGTH ? 0 : AV_RB32(buf);
    return c.scenario == INFO_FAIL ? XEVD_ERR_UNEXPECTED : XEVD_OK;
}
static int decode_nal(XEVD id, XEVD_BITB *bits, XEVD_STAT *stat)
{
    int kind = *(uint8_t *)bits->addr;
    printf("decode %d length %d dts %lld\n", kind, bits->ssize, (long long)bits->ts[XEVD_TS_DTS]);
    c.attachment = bits->pdata[0];
    stat->read = bits->ssize - (c.scenario == PARTIAL_READ);
    stat->nalu_type = kind;
    stat->fnum = kind == 24 || c.scenario == NO_FRAME ? -1 : 3;
    stat->stype = XEVD_ST_I;
    return c.scenario == BITSTREAM_FAIL ? XEVD_ERR_UNEXPECTED : XEVD_OK;
}
static int configure_decoder(XEVD id, int prop, void *buf, int *size)
{
    int value = 0, fail = -1;
    switch (prop) {
    case XEVD_CFG_GET_CODED_WIDTH: value = 16; fail = WIDTH_FAIL; break;
    case XEVD_CFG_GET_CODED_HEIGHT: value = 8; fail = HEIGHT_FAIL; break;
    case XEVD_CFG_GET_WIDTH: value = 11; fail = DISPLAY_WIDTH_FAIL; break;
    case XEVD_CFG_GET_HEIGHT: value = 5; fail = DISPLAY_HEIGHT_FAIL; break;
    case XEVD_CFG_GET_COLOR_SPACE:
        value = c.scenario == BAD_COLOR ? 19 :
                c.scenario == GRAY_FORMAT ? XEVD_CS_YCBCR400_10LE :
                c.scenario == Y422_FORMAT ? XEVD_CS_YCBCR422_10LE :
                c.scenario == Y444_FORMAT ? XEVD_CS_YCBCR444_10LE : XEVD_CS_YCBCR420_10LE;
        fail = COLOR_FAIL; break;
    case XEVD_CFG_GET_MAX_CODING_DELAY: value = 1; fail = DELAY_FAIL; break;
    }
    printf("config %d size %d\n", prop, *size);
    if ((int)c.scenario == fail)
        return XEVD_ERR_UNEXPECTED;
    *(int *)buf = value;
    return XEVD_OK;
}
static int release_image(XEVD_IMGB *img) { puts("release image"); return 0; }
static int pull_image(XEVD id, XEVD_IMGB **out)
{
    c.pulls++;
    if (c.submitted > 1) {
        if (c.scenario == DRAIN_FAIL) return XEVD_ERR_UNKNOWN;
        if (c.scenario == DRAIN_EMPTY) return XEVD_OK;
        if (c.scenario != DELAYED || c.delivered) return XEVD_ERR_UNEXPECTED;
    } else if (c.scenario == PULL_FAIL) {
        return XEVD_ERR_UNKNOWN;
    } else if (c.scenario == DELAYED) {
        return XEVD_OK_FRM_DELAYED;
    } else if (c.scenario == MISSING_IMAGE) {
        return XEVD_OK;
    }
    XEVD_IMGB *im = &c.image;
    c.delivered = 1;
    im->cs = c.scenario == BAD_IMAGE_COLOR ? XEVD_CS_YCBCR444_10LE : XEVD_CS_YCBCR420_10LE;
    im->w[0] = c.scenario == NEED_RESIZE || c.scenario == RESIZE_FAIL ? 13 : 11;
    im->h[0] = 5;
    for (int p = 0; p < 3; p++) {
        im->s[p] = (c.orientation & 1) ? -39 : 39;
        im->a[p] = c.source[p] + ((c.orientation & 1) ? 256 : 0);
    }
    im->release = release_image;
    im->pdata[0] = c.scenario == MISSING_ATTACHMENT ? NULL : c.attachment;
    im->ts[XEVD_TS_PTS] = 47;
    im->ts[XEVD_TS_DTS] = 31;
    *out = im;
    return XEVD_OK;
}
static int dimensions(AVCodecContext *av, int w, int h)
{
    if (c.scenario == RESIZE_FAIL) return AVERROR(EINVAL);
    av->width = w;
    av->height = h;
    return 0;
}
static int get_buffer(AVCodecContext *av, AVFrame *f, int flags)
{
    if (c.scenario == BUFFER_FAIL) return AVERROR(ENOENT);
    for (int p = 0; p < 3; p++) {
        f->linesize[p] = (c.orientation & 2) ? -37 : 37;
        f->data[p] = c.target[p] + ((c.orientation & 2) ? 256 : 0);
    }
    return 0;
}
static int props(const AVCodecContext *av, AVFrame *frame, const AVPacket *pkt)
{
    return c.scenario == PROP_FAIL ? AVERROR(ENOENT) : 0;
}
static void log_line(void *ctx, int level, const char *fmt, va_list args)
{
    printf("log %d ", level);
    vprintf(fmt, args);
}

#define xevd_create create_decoder
#define xevd_delete delete_decoder
#define xevd_info read_info
#define xevd_decode decode_nal
#define xevd_config configure_decoder
#define xevd_pull pull_image
#define av_packet_alloc new_packet
#define av_packet_free release_packet
#define ff_decode_get_packet get_packet
#define ff_set_dimensions dimensions
#define ff_get_buffer get_buffer
#define ff_decode_frame_props_from_pkt props
#include "libavcodec/libxevd.c"
#undef av_packet_free

int main(void)
{
    const int requested[] = { -1, 0, 3, 127 };
    AVFrame *f = av_frame_alloc();
    av_log_set_callback(log_line);
    for (int s = 0; s < SCENARIOS; s++) {
        for (unsigned orient = 0; orient < 4; orient++) {
            XevdContext state = { 0 };
            AVCodecContext av = { .priv_data = &state, .thread_count = requested[orient] };
            memset(&c, 0, sizeof(c));
            c.scenario = s;
            c.orientation = orient;
            for (unsigned p = 0; p < 3; p++)
                for (unsigned i = 0; i < sizeof(c.source[p]); i++)
                    c.source[p][i] = (i * 13 + p * 41) & 255;
            memset(c.target, 0x3d, sizeof(c.target));
            int opened = libxevd_init(&av);
            printf("case %d/%u opened %d\n", s, orient, opened);
            if (opened >= 0) {
                for (unsigned i = 0; i < 3; i++) {
                    int rc = libxevd_receive_frame(&av, f);
                    printf("step %u rc %d drain %d pulls %u config %d %d %d %d %d %d props %d %d %"PRId64" %"PRId64"\n",
                           i, rc, state.draining_mode, c.pulls, av.coded_width, av.coded_height,
                           av.width, av.height, av.pix_fmt, av.has_b_frames, f->pict_type, f->flags, f->pts, f->pkt_dts);
                    fwrite(c.target, 1, sizeof(c.target), stdout);
                    av_frame_unref(f);
                }
            }
            printf("close %d\n", libxevd_close(&av));
            for (unsigned i = 0; i < c.allocated; i++)
                av_packet_free(&c.packets[i]);
        }
    }
    av_frame_free(&f);
    return ferror(stdout);
}
