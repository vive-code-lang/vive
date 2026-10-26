/* Compare two callers on the same preallocated libavutil layouts. */
#define _POSIX_C_SOURCE 200809L
#include "image.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavutil/frame.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale.h"

static const char *const names[] = {
    "monow", "monob", "gray", "gray16be", "rgb24", "rgb48be", "rgba", "ya8", "ya16be"
};

static AVFrame *frame(int id, int w, int h)
{
    AVFrame *f = av_frame_alloc();
    if (!f) return NULL;
    f->format = av_get_pix_fmt(names[id]);
    f->width = w;
    f->height = h;
    if (av_frame_get_buffer(f, 32) < 0) {
        av_frame_free(&f);
        return NULL;
    }
    memset(f->data[0], 0xD6, (size_t)f->linesize[0] * h);
    return f;
}

static bool rows(const char *path, AVFrame *f, size_t active, bool load)
{
    FILE *in = fopen(path, "rb");
    if (!in) return false;
    uint8_t *buf = malloc(active);
    bool ok = buf != NULL;
    for (int y = 0; ok && y < f->height; ++y) {
        uint8_t *row = f->data[0] + (size_t)y * f->linesize[0];
        ok = fread(buf, 1, active, in) == active;
        if (ok && load) memcpy(row, buf, active);
        if (ok && !load) ok = memcmp(buf, row, active) == 0;
        if (!ok) fprintf(stderr, "%s differs at row %d\n", path, y);
    }
    ok = ok && fgetc(in) == EOF;
    free(buf);
    fclose(in);
    return ok;
}

static uint64_t ns(void)
{
    struct timespec stamp;
    clock_gettime(CLOCK_MONOTONIC, &stamp);
    return (uint64_t)stamp.tv_sec * 1000000000 + stamp.tv_nsec;
}

typedef bool Packed(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,
                    uint64_t,uint64_t,uint64_t *);
#ifdef COMPARE_GENERIC
extern Packed vive_sws_generic;
#endif

static bool checked(Packed *convert, const AVFrame *src, AVFrame *dst, int from, int to, uint64_t sw, uint64_t dw)
{
    uint64_t written = 0;
    size_t ss = src->linesize[0], ds = dst->linesize[0];
    size_t ns = ss*(src->height-1) + sw, nd = ds*(dst->height-1) + dw;
    return convert(src->data[0], ns, dst->data[0], nd, from, to, src->width, src->height,
                          ss, ds, &written) && written == nd;
}

int main(int argc, char **argv)
{
    if (argc != 9) return 2;
    int from = atoi(argv[1]), to = atoi(argv[2]), w = atoi(argv[3]), h = atoi(argv[4]);
    int repeats = atoi(argv[7]), blocks = atoi(argv[8]);
    uint64_t sw, dw;
    if (!vive_sws_row_bytes(from, w, &sw) || !vive_sws_row_bytes(to, w, &dw) || h < 1) return 2;
    AVFrame *src = frame(from, w, h), *upstream = frame(to, w, h), *vive = frame(to, w, h);
    AVFrame *control = NULL;
#ifdef COMPARE_GENERIC
    control = frame(to, w, h);
    if (!control) return 1;
    const int arms = 3;
    static const int perms[][3] = {{0,1,2},{1,2,0},{2,0,1},{2,1,0},{1,0,2},{0,2,1}};
#else
    const int arms = 2;
#endif
    const char *const labels[] = {"stock", "vive", "generic"};
    SwsContext *sws = sws_alloc_context();
    int rc = 1;
    if (!src || !upstream || !vive || !sws || !rows(argv[5], src, sw, true)) goto done;
    sws->threads = 1;
    for (int i = 0; i < 2; ++i) {
        if (sws_scale_frame(sws, upstream, src) < 0 || !checked(vive_sws_image, src, vive, from, to, sw, dw)) goto done;
#ifdef COMPARE_GENERIC
        if (!checked(vive_sws_generic, src, control, from, to, sw, dw)) goto done;
#endif
    }
    if (!rows(argv[6], upstream, dw, false) || !rows(argv[6], vive, dw, false) ||
        (control && !rows(argv[6], control, dw, false))) goto done;
    for (int block = 0; block < blocks; ++block) {
        for (int pos = 0; pos < arms; ++pos) {
#ifdef COMPARE_GENERIC
            int arm = perms[block % 6][pos];
#else
            int arm = (block + pos) & 1;
#endif
            uint64_t start = ns();
            for (int i = 0; i < repeats; ++i) {
                if (arm == 0) {
                    if (sws_scale_frame(sws, upstream, src) < 0) goto done;
                } else if (arm == 1) {
                    if (!checked(vive_sws_image, src, vive, from, to, sw, dw)) goto done;
                }
#ifdef COMPARE_GENERIC
                else if (!checked(vive_sws_generic, src, control, from, to, sw, dw)) goto done;
#endif
            }
            printf("%d\t%d\t%s\t%d\t%" PRIu64 "\n", block, pos, labels[arm], repeats, ns() - start);
        }
    }
    if (!rows(argv[6], upstream, dw, false) || !rows(argv[6], vive, dw, false) ||
        (control && !rows(argv[6], control, dw, false))) goto done;
    rc = 0;
done:
    sws_free_context(&sws);
    av_frame_free(&control);
    av_frame_free(&src);
    av_frame_free(&upstream);
    av_frame_free(&vive);
    return rc;
}
