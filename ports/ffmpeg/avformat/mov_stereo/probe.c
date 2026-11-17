/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/avio_internal.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/stereo3d.h"
#include "libavutil/spherical.h"

void most_probe_read(int op, int flags, int limit, uint64_t declared, const uint8_t *data, unsigned size);
void most_probe_write(void);
void most_hex(const uint8_t *data, size_t size);

#if defined(MOST_READ)
#include "libavformat/mov.c"
void most_probe_read(int op, int flags, int limit, uint64_t declared, const uint8_t *data, unsigned size)
{
    AVFormatContext *fc = avformat_alloc_context();
    AVStream *st = flags & 1 ? NULL : avformat_new_stream(fc, NULL);
    MOVContext c = { .fc = fc };
    MOVStreamContext sc = { 0 };
    MOVAtom atom = { .size = (int64_t)declared };
    FFIOContext io;
    ffio_init_read_context(&io, data, size);
    if (st) st->priv_data = &sc;
    if (flags & 2) {
        sc.stereo3d = av_stereo3d_alloc_size(&sc.stereo3d_size);
        *sc.stereo3d = (AVStereo3D){ .type = AV_STEREO3D_COLUMNS, .flags = 0x318, .view = AV_STEREO3D_VIEW_RIGHT,
            .primary_eye = AV_PRIMARY_EYE_LEFT, .baseline = 123, .horizontal_disparity_adjustment = { -13,77 },
            .horizontal_field_of_view = { 19,31 } };
    }
    AVStereo3D *original = sc.stereo3d;
    if (limit >= 0) av_max_alloc(limit);
    int ret = op == 'S' ? mov_read_st3d(&c, &io.pub, atom) :
              op == 'F' ? mov_read_hfov(&c, &io.pub, atom) : mov_read_vexu(&c, &io.pub, atom);
    av_max_alloc(SIZE_MAX);
    printf("read %c %d %"PRId64" %d %d %zu %d ", op, ret, avio_tell(&io.pub), io.pub.error, io.pub.eof_reached,
           sc.stereo3d_size, sc.stereo3d && sc.stereo3d == original);
    if (sc.stereo3d) most_hex((uint8_t *)sc.stereo3d, sc.stereo3d_size);
    printf(" sphere %zu ", sc.spherical_size);
    if (sc.spherical) most_hex((uint8_t *)sc.spherical, sc.spherical_size);
    av_free(sc.stereo3d); av_free(sc.spherical);
    if (st) st->priv_data = NULL;
    avformat_free_context(fc);
}
#elif defined(MOST_WRITE)
#include "libavformat/movenc.c"
void most_probe_write(void)
{
    const uint32_t numbers[] = { 0, 1, 0xffffffff, 0x80000000, 81923, 0x7fffffff };
    const int denominators[] = {1, 3, 1000, 10000, 7, 0};
    const int spherical[] = {-1, 0, 1, 3, 4, 7};
    AVFormatContext *fc = avformat_alloc_context();
    for (int type = -1; type < 10; type++)
        for (int view = 0; view <= 4; view++)
            for (int flags = 0; flags <= 3; flags++)
                for (int i = 0; i < FF_ARRAY_ELEMS(numbers); i++) {
                    AVStereo3D stereo = {
                        .type = type, .view = view, .flags = flags, .primary_eye = i < 4 ? i : 0,
                        .baseline = numbers[i], .horizontal_disparity_adjustment = { (int32_t)numbers[i],denominators[i] },
                        .horizontal_field_of_view = { (int32_t)numbers[i],denominators[i] }
                    };
                    AVSphericalMapping sphere = { .projection = spherical[i] };
                    AVIOContext *io; uint8_t *bytes;
                    avio_open_dyn_buf(&io);
                    printf("write %d %d %d %d ", type, view, flags, i);
                    int s = mov_write_st3d_tag(fc, io, &stereo);
                    mov_write_hfov_tag(fc, io, &stereo);
                    int v = mov_write_vexu_tag(fc, io, type < 0 ? NULL : &stereo, spherical[i] < 0 ? NULL : &sphere);
                    int n = avio_close_dyn_buf(io, &bytes);
                    printf(" sizes %d %d ", s,v);
                    most_hex(bytes,n); putchar('\n');
                    av_free(bytes);
                }
    avformat_free_context(fc);
}
#else
static void capture(void *p, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        printf("[%d] ", level);
        vprintf(format, args);
    }
}
void most_hex(const uint8_t *data, size_t n)
{
    for (size_t i = 0; i < n; i++) printf("%02x",data[i]);
}
int main(int argc, char **argv)
{
    uint8_t hdr[20];
    av_log_set_callback(capture);
    if (argc == 2) { most_probe_write(); return 0; }
    while (fread(hdr,1,sizeof(hdr),stdin) == sizeof(hdr)) {
        unsigned n = AV_RB32(hdr + 16);
        uint8_t *data = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!data || fread(data,1,n,stdin) != n) return 2;
        most_probe_read(hdr[0], hdr[1], (int32_t)AV_RB32(hdr + 4), AV_RB64(hdr + 8), data, n);
        av_free(data);
        puts("\nEND");
    }
    return ferror(stdin) || ferror(stdout);
}
#endif
