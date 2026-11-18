/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fbdev_session.h>

static AVFormatContext *out_context(uint64_t h) { return (void *)(uintptr_t)h; }
static FBDevContext *out_state(uint64_t h) { return out_context(h)->priv_data; }
static FFViveFrameBuffer out_device(uint64_t h) { return VIVE_FB_SESSION(out_context(h), out_state(h), 1); }

bool ff_vive_fb_video_stream(uint64_t h, uint64_t *valid)
{
    AVFormatContext *s = out_context(h);
    *valid = s->nb_streams == 1 && s->streams[0]->codecpar->codec_type == AVMEDIA_TYPE_VIDEO;
    if (!*valid)
        av_log(s, AV_LOG_ERROR, "Only a single video stream is supported.\n");
    return true;
}

bool ff_vive_fb_out_connect(uint64_t h, uint64_t *status)
{
    FFViveFrameBuffer d = out_device(h);
    uint64_t format;
    *status = ff_vive_fb_prepare(&d, &format);
    return true;
}

bool ff_vive_fb_out_release(uint64_t h)
{
    FFViveFrameBuffer d = out_device(h);
    ff_vive_fb_release(&d);
    return true;
}

bool ff_vive_fb_out_refresh(uint64_t h)
{
    FFViveFrameBuffer d = out_device(h);
    ff_vive_fb_refresh(&d);
    return true;
}

bool ff_vive_fb_same_format(uint64_t h, uint64_t *same)
{
    AVFormatContext *s = out_context(h);
    enum AVPixelFormat have = ff_get_pixfmt_from_fb_varinfo(&out_state(h)->varinfo);
    enum AVPixelFormat want = s->streams[0]->codecpar->format;
    *same = have != AV_PIX_FMT_NONE && have == want;
    if (!*same)
        av_log(s, AV_LOG_ERROR, "Pixel format %s is not supported, use %s\n", av_get_pix_fmt_name(want), av_get_pix_fmt_name(have));
    return true;
}

bool ff_vive_fb_draw_packet(uint64_t h, uint64_t p, uint64_t *valid)
{
    FBDevContext *d = out_state(h);
    AVCodecParameters *par = out_context(h)->streams[0]->codecpar;
    AVPacket *pkt = (void *)(uintptr_t)p;
    unsigned bpp = (d->varinfo.bits_per_pixel + 7) / 8;
    return vive_fbdev_draw(pkt->data, pkt->size, d->data, d->fixinfo.smem_len,
                           par->width, par->height, (uint64_t)par->width * bpp,
                           d->varinfo.xres, d->varinfo.yres, d->fixinfo.line_length,
                           d->varinfo.xoffset, d->varinfo.yoffset, bpp, d->xoffset, d->yoffset, valid);
}

static av_cold int fbdev_write_header(AVFormatContext *s)
{
    uint64_t ret;
    return vive_fbdev_output_open((uintptr_t)s, AVERROR(EINVAL), &ret) ? (int)ret : AVERROR_BUG;
}

static int fbdev_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    uint64_t ret;
    return vive_fbdev_output_packet((uintptr_t)s, (uintptr_t)pkt, AVERROR(EINVAL), &ret) ? (int)ret : AVERROR_BUG;
}

static av_cold int fbdev_write_trailer(AVFormatContext *s)
{
    uint64_t ret;
    return vive_fbdev_output_close((uintptr_t)s, &ret) ? (int)ret : AVERROR_BUG;
}
