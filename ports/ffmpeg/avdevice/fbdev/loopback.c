/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Every framebuffer operation uses this array, including the enumeration
 * fixture. There is no fallback that opens a framebuffer or reads a screen. */
#include <errno.h>
#include <fcntl.h>
#include <linux/fb.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
#include "libavutil/opt.h"
#include "libavutil/pixdesc.h"
#include "libavdevice/avdevice.h"
#include "libavformat/demux.h"
#include "libavformat/mux.h"

enum { FD = 918, SIZE = 140, PITCH = 21 };
static uint8_t pixels[SIZE];
static unsigned panx, pany;
static int opened, closed, maps, unmapped, listing, fail_after_first, fail_request, format;
static int64_t now;
static const struct {
    unsigned bits, red, green, blue;
    enum AVPixelFormat pixel;
} formats[] = {
    {24,0,8,16,AV_PIX_FMT_RGB24}, {24,16,8,0,AV_PIX_FMT_BGR24},
    {32,0,8,16,AV_PIX_FMT_RGBA}, {32,16,8,0,AV_PIX_FMT_BGRA},
    {32,8,16,24,AV_PIX_FMT_ARGB}, {16,11,5,0,AV_PIX_FMT_RGB565},
    {32,24,16,8,AV_PIX_FMT_ABGR}, {12,0,0,0,AV_PIX_FMT_NONE},
};

static void require(int ok, const char *what)
{
    if (!ok) {
        fprintf(stderr, "framebuffer fixture failed: %s\n", what);
        exit(1);
    }
}

int __wrap_avpriv_open(const char *path, int flags, ...)
{
    if (listing) {
        int i = -1;
        char junk;
        require(sscanf(path, "/dev/fb%d%c", &i, &junk) == 1 && i >= 0 && i < 32, "enumeration path");
        if (i == 0 || i == 2 || (i == 1 && fail_after_first)) {
            opened++;
            return FD + i;
        }
        errno = ENOENT;
        return -1;
    }
    require(!strcmp(path, "synthetic-fb"), "explicit fake path");
    opened++;
    return FD;
}

int __real_close(int);
int __wrap_close(int fd)
{
    if (fd < FD || fd > FD + 2) return __real_close(fd);
    closed++;
    return 0;
}

int __wrap_ioctl(int fd, unsigned long request, ...)
{
    require(fd >= FD && fd <= FD + 2, "fake ioctl descriptor");
    va_list args;
    va_start(args, request);
    void *arg = va_arg(args, void *);
    va_end(args);
    if (fd == FD + 1 || (int)request == fail_request) {
        errno = EIO;
        return -1;
    }
    if (request == FBIOGET_VSCREENINFO) {
        struct fb_var_screeninfo *v = arg;
        memset(v, 0, sizeof(*v));
        v->xres = 4; v->yres = 3; v->xoffset = panx; v->yoffset = pany;
        v->bits_per_pixel = formats[format].bits;
        v->red.offset = formats[format].red; v->green.offset = formats[format].green;
        v->blue.offset = formats[format].blue;
    } else if (request == FBIOGET_FSCREENINFO) {
        struct fb_fix_screeninfo *f = arg;
        memset(f, 0, sizeof(*f));
        snprintf(f->id, sizeof(f->id), "fake-%d", fd-FD);
        f->smem_len = SIZE;
        f->line_length = PITCH;
    } else abort();
    return 0;
}

void *__real_mmap(void *, size_t, int, int, int, off_t);
void *__wrap_mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off)
{
    if (fd != FD) return __real_mmap(addr, len, prot, flags, fd, off);
    require(len == SIZE && flags == MAP_SHARED && off == 0, "mapped shape");
    maps++;
    return pixels;
}
void *__wrap_mmap64(void *addr, size_t len, int prot, int flags, int fd, int64_t off)
{
    return __wrap_mmap(addr, len, prot, flags, fd, (off_t)off);
}
int __real_munmap(void *, size_t);
int __wrap_munmap(void *addr, size_t len)
{
    if (addr != pixels) return __real_munmap(addr, len);
    require(len == SIZE, "unmapped shape");
    unmapped++;
    return 0;
}
int64_t __wrap_av_gettime(void) { return 123450000; }
int64_t __wrap_av_gettime_relative(void) { return now; }
int __wrap_nanosleep(const struct timespec *delay, struct timespec *remaining)
{
    now += (int64_t)delay->tv_sec * 1000000 + delay->tv_nsec / 1000;
    return 0;
}

static AVFormatContext *input(void)
{
    const FFInputFormat *d = ffifmt(av_find_input_format("fbdev"));
    AVFormatContext *s = avformat_alloc_context();
    s->iformat = &d->p;
    s->url = av_strdup("synthetic-fb");
    s->priv_data = av_mallocz(d->priv_data_size);
    *(const AVClass **)s->priv_data = d->p.priv_class;
    av_opt_set_defaults(s->priv_data);
    return s;
}

static void capture(int index, int invalid)
{
    AVFormatContext *s = input();
    const FFInputFormat *d = ffifmt(s->iformat);
    AVPacket *pkt = av_packet_alloc();
    format = index;
    int bpp = (formats[format].bits + 7) / 8;
    s->flags |= AVFMT_FLAG_NONBLOCK;
    panx = pany = 1;
    now = 1000000;
    for (int i = 0; i < SIZE; i++) pixels[i] = (i * 43 + 13) & 255;
    int ret = d->read_header(s);
    require(!ret, "capture header");
    AVStream *st = s->streams[0];
    require(st->codecpar->width == 4 && st->codecpar->height == 3 &&
            st->codecpar->format == formats[index].pixel && st->codecpar->bit_rate == 4*3*bpp*25*8, "capture stream");
    if (invalid) {
        pany = 999;
        require(d->read_packet(s, pkt) == AVERROR(EINVAL) && !pkt->size, "invalid pan refusal");
    } else {
        for (int j = 0; j < 3; j++) {
            ret = d->read_packet(s, pkt);
            require(ret == 12*bpp && pkt->size == ret && pkt->pts == 123450000, "capture timestamps and size");
            for (int y = 0; y < 3; y++)
                require(!memcmp(pkt->data+y*4*bpp, pixels+(pany+y)*PITCH+panx*bpp, 4*bpp), "panned source row");
            av_packet_unref(pkt);
            if (j == 2) break;
            require(d->read_packet(s, pkt) == AVERROR(EAGAIN), "frame period");
            panx = !panx;
            if (j == 1)
                s->flags &= ~AVFMT_FLAG_NONBLOCK;
            else
                now += 40000;
        }
    }
    d->read_close(s);
    av_packet_free(&pkt);
    avformat_free_context(s);
    printf("capture %s %s\n", av_get_pix_fmt_name(formats[index].pixel), invalid ? "bounds" : "paced");
}

static void playback(int w, int h, int x, int y, int bits, int short_packet)
{
    AVFormatContext *s = NULL;
    require(avformat_alloc_output_context2(&s, NULL, "fbdev", "synthetic-fb") == 0, "output context");
    AVStream *st = avformat_new_stream(s, NULL);
    AVCodecParameters *p = st->codecpar;
    p->codec_type = AVMEDIA_TYPE_VIDEO; p->codec_id = AV_CODEC_ID_RAWVIDEO;
    p->format = AV_PIX_FMT_RGB24; p->width = w; p->height = h; p->bits_per_coded_sample = bits;
    av_opt_set_int(s->priv_data, "xoffset", x, 0);
    av_opt_set_int(s->priv_data, "yoffset", y, 0);
    const FFOutputFormat *d = ffofmt(s->oformat);
    format = 0; panx = pany = 1;
    require(d->write_header(s) == 0, "output header");
    uint8_t source[144], expected[SIZE];
    memset(expected, 0x5a, SIZE);
    memset(pixels, 0x5a, SIZE);
    for (int i = 0; i < w*h*3; i++) source[i] = (i + 4) * 7;
    AVPacket pkt = {.data=source, .size=short_packet ? 1 : w*h*3};
    int ret = d->write_packet(s, &pkt);
    require(ret == (short_packet ? AVERROR(EINVAL) : 0), "output result");
    if (!short_packet) {
        for (int sy = 0; sy < h; sy++)
            for (int sx = 0; sx < w; sx++) {
                int64_t dx = (int64_t)x+sx, dy = (int64_t)y+sy;
                if (dx >= 0 && dx < 4 && dy >= 0 && dy < 3)
                    memcpy(expected+(dy+pany)*PITCH+(dx+panx)*3, source+(sy*w+sx)*3, 3);
            }
    }
    require(!memcmp(expected,pixels,SIZE), "clipped raster and untouched row padding");
    d->write_trailer(s);
    avformat_free_context(s);
    printf("playback %dx%d at %d,%d bits %d bytes %d\n",w,h,x,y,bits,pkt.size);
}

static void device_list(int fail_midway)
{
    listing = 1; fail_after_first = fail_midway;
    setenv("FRAMEBUFFER", "/dev/fb2", 1);
    AVDeviceInfoList *list = NULL;
    require(avdevice_list_input_sources(av_find_input_format("fbdev"), NULL, NULL, &list) == 2, "source list");
    require(list && list->default_device == 1 && !strcmp(list->devices[0]->device_description,"fake-0") &&
            !strcmp(list->devices[1]->device_name,"/dev/fb2"), "owned list entries and default");
    avdevice_free_list_devices(&list);
    listing = 0;
    printf("list 2 default 1 ioctl_failure %d\n",fail_midway);
}

static void header_failure(void)
{
    AVFormatContext *s = input();
    const FFInputFormat *d = ffifmt(s->iformat);
    fail_request = FBIOGET_FSCREENINFO;
    require(d->read_header(s) == AVERROR(EIO), "ioctl failure");
    fail_request = 0;
    avformat_free_context(s);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    avdevice_register_all();
    if (!strcmp(argv[1],"extended")) {
        capture(6,0);
        capture(0,1);
        playback(6,5,-2,-2,24,0);
        playback(3,2,0,0,0,0);
        playback(3,2,INT_MIN,INT_MAX,24,0);
        playback(3,2,0,0,24,1);
        device_list(1);
    } else {
        for (int i = 0; i < 6; i++) capture(i,0);
        playback(3,2,0,0,24,0); playback(3,2,2,2,24,0);
        playback(3,2,-1,-1,24,0); playback(3,2,9,8,24,0);
        device_list(0);
        header_failure();
    }
    require(opened == closed && maps == unmapped, "endpoint lifetime");
    return 0;
}
