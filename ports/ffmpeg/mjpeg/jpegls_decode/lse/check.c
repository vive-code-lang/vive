/* Compare full marker effects with the original decoder, including the state seen by its log callback. */
#include <assert.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavcodec/mjpegdec.h"
#include "libavcodec/jpeglsdec.h"

int original_lse(MJpegDecodeContext *s);

typedef struct {
    MJpegDecodeContext s;
    AVCodecContext av;
    AVFrame frame;
    uint32_t palette[256];
    char log[2048];
    const uint8_t *base;
} Side;

static Side sides[2], *logging;
static unsigned cases;

static unsigned consumed(const Side *d)
{
    return (uintptr_t)d->s.gB.buffer - (uintptr_t)d->base;
}

static void log_event(void *ctx, int level, const char *fmt, va_list ap)
{
    Side *d = logging;
    size_t n = strlen(d->log);
    int used = snprintf(d->log + n, sizeof(d->log) - n, "[%d %u %d %d %d] ",
                        level, consumed(d), d->s.palette_index, d->s.force_pal8, d->s.maxval);
    assert(used >= 0 && (size_t)used < sizeof(d->log) - n);
    n += used;
    used = vsnprintf(d->log + n, sizeof(d->log) - n, fmt, ap);
    assert(used >= 0 && (size_t)used < sizeof(d->log) - n);
}

static void trial(int len, int id, int width, int bytes, int maxval, int depth,
                  int first, int force, int layout, uint8_t *page_end)
{
    uint8_t packet[64 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    uint8_t *exact = page_end - bytes;
    packet[0] = len >> 8;
    packet[1] = len;
    packet[2] = id;
    packet[3] = 83;
    packet[4] = width;
    for (int i = 5; i < bytes; ++i)
        packet[i] = i * 37 + bytes;
    memset(packet + bytes, 0, sizeof(packet) - bytes);
    memcpy(exact, packet, bytes);

    int status[2];
    for (unsigned i = 0; i < 2; i++) {
        Side *d = logging = &sides[i];
        d->s.avctx = &d->av;
        d->s.picture_ptr = &d->frame;
        d->av.debug = FF_DEBUG_PICT_INFO;
        d->av.pix_fmt = layout == 3 ? AV_PIX_FMT_RGB24 : AV_PIX_FMT_GRAY8;
        d->frame.format = layout == 4 ? AV_PIX_FMT_RGB24 : AV_PIX_FMT_PAL8;
        d->frame.data[1] = layout == 0 ? NULL : (uint8_t *)d->palette;
        d->av.bits_per_raw_sample = depth;
        d->s.maxval = maxval;
        d->s.t1 = 15; d->s.t2 = 38; d->s.t3 = 90; d->s.reset = 71;
        d->s.palette_index = first;
        d->s.force_pal8 = force;
        for (unsigned j = 0; j < 256; ++j)
            d->palette[j] = 0xAABBCCDD - j;
        d->log[0] = 0;
        d->base = i ? exact : packet;
        bytestream2_init(&d->s.gB, d->base, bytes);
        status[i] = i ? ff_jpegls_decode_lse(&d->s) : original_lse(&d->s);
    }

    Side *a = &sides[0], *b = &sides[1];
    if (status[0] != status[1] || consumed(a) != consumed(b) ||
        a->s.maxval != b->s.maxval || a->s.t1 != b->s.t1 || a->s.t2 != b->s.t2 ||
        a->s.t3 != b->s.t3 || a->s.reset != b->s.reset ||
        a->s.palette_index != b->s.palette_index || a->s.force_pal8 != b->s.force_pal8 ||
        memcmp(a->palette, b->palette, sizeof(a->palette)) || strcmp(a->log, b->log)) {
        fprintf(stderr, "case %u len=%d id=%d width=%d bytes=%d max=%d depth=%d "
                "first=%d force=%d layout=%d, return %d/%d, cursor %u/%u\nstock %schecked %s",
                cases, len,id,width,bytes,maxval,depth,first,force,layout,
                status[0],status[1],consumed(a),consumed(b),a->log,b->log);
        exit(1);
    }
    cases++;
}

int main(void)
{
    long page = sysconf(_SC_PAGESIZE);
    uint8_t *map = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(map != MAP_FAILED && !mprotect(map + page, page, PROT_NONE));
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(log_event);
    const int lengths[] = {0, 2, 4, 5, 6, 9, 12, 13, 14, 64, 65535};
    const int maxima[] = {0, 1, 3, 254, 255, 256, 16381, 65535};
    const int indices[] = {0, 1, 4, 37, 255, 256};
    for (int id = 0; id < 7; ++id)
        for (int n = 0; n < 16; ++n)
            for (unsigned k = 0; k < sizeof(lengths)/sizeof(*lengths); ++k)
                trial(lengths[k], id, 3, n, 17, 8, 2, 1, 1, map + page);
    for (int id = 2; id <= 3; ++id)
        for (int w = 0; w <= 5; ++w)
            for (int layout = 0; layout <= 4; ++layout)
                for (int depth = 0; depth <= 9; ++depth)
                    for (int max = 0; max < 8; ++max)
                        for (int first = 0; first < 6; ++first)
                            trial(lengths[(w + first + depth) % 11], id, w,
                                  5 + (layout + first + max) % 15, maxima[max], depth,
                                  indices[first], (depth + first) % 3, layout, map + page);
    printf("%u LSE marker comparisons matched cursor, return, coding parameters, palette and diagnostic state\n", cases);
    munmap(map, 2 * page);
}
