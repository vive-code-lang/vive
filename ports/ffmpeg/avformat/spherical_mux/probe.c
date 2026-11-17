/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavutil/spherical.h"

void mov_sphere_probe(const AVSphericalMapping *m, int vexu, int bitexact, int mode);
void mkv_sphere_probe(const AVSphericalMapping *m, const int32_t *matrix);
void sphere_bytes(const uint8_t *data, int n);

#if defined(SPHERE_MOV_PROBE)
#include "libavformat/movenc.c"

typedef struct Sink {
    uint8_t data[512];
    int used, pos, writes, seeks, refuse;
} Sink;

static int sink_write(void *opaque, const uint8_t *buf, int n)
{
    Sink *s = opaque;
    if (++s->writes == s->refuse)
        return AVERROR(EIO);
    av_assert0(s->pos + n <= sizeof(s->data));
    memcpy(s->data + s->pos, buf, n);
    s->pos += n;
    s->used = FFMAX(s->used, s->pos);
    return n;
}
static int64_t sink_seek(void *opaque, int64_t offset, int whence)
{
    Sink *s = opaque;
    s->seeks++;
    if (whence == AVSEEK_SIZE)
        return s->used;
    if (whence != SEEK_SET || offset < 0 || offset >= sizeof(s->data))
        return AVERROR(EINVAL);
    return s->pos = offset;
}

void mov_sphere_probe(const AVSphericalMapping *m, int vexu, int bitexact, int mode)
{
    static const int sizes[] = { 1, 7, 31, 128, 7, 7, 7 };
    Sink sink = { .refuse = mode == 6 ? 3 : -1 };
    AVFormatContext *s = avformat_alloc_context();
    AVIOContext *io = avio_alloc_context(av_malloc(sizes[mode]), sizes[mode], 1, &sink,
                                         NULL, sink_write, mode == 4 ? NULL : sink_seek);
    AVStereo3D stereo = { .type = AV_STEREO3D_SIDEBYSIDE, .view = AV_STEREO3D_VIEW_LEFT };
    int status;
    int64_t pos;
    s->flags = bitexact ? AVFMT_FLAG_BITEXACT : 0;
    avio_w8(io, 0x37);
    if (vexu)
        status = mov_write_vexu_tag(s, io, mode == 5 ? &stereo : NULL, m);
    else
        status = mov_write_sv3d_tag(s, io, (AVSphericalMapping *)m);
    pos = avio_tell(io);
    avio_flush(io);
    printf(" %d %"PRId64" %d %d %d ", status, pos, io->error, sink.writes, sink.seeks);
    sphere_bytes(sink.data, sink.used);
    av_freep(&io->buffer);
    avio_context_free(&io);
    avformat_free_context(s);
}

#elif defined(SPHERE_MKV_PROBE)
#include "libavformat/matroskaenc.c"

void mkv_sphere_probe(const AVSphericalMapping *m, const int32_t *matrix)
{
    EBML_WRITER(MAX_VIDEO_PROJECTION_ELEMS + 1);
    AVPacketSideData sd[2];
    AVCodecParameters par = { .coded_side_data = sd };
    AVIOContext *io;
    uint8_t private[20], *result;
    int linked = 0;
    if (m)
        sd[par.nb_coded_side_data++] = (AVPacketSideData){ .type = AV_PKT_DATA_SPHERICAL, .data = (uint8_t *)m, .size = sizeof(*m) };
    if (matrix)
        sd[par.nb_coded_side_data++] = (AVPacketSideData){ .type = AV_PKT_DATA_DISPLAYMATRIX, .data = (uint8_t *)matrix, .size = 36 };
    memset(private, 0xab, sizeof(private));
    ebml_writer_open_master(&writer, MATROSKA_ID_TRACKVIDEO);
    mkv_write_video_projection(NULL, &writer, &par, private);
    ebml_writer_close_master(&writer);
    for (int i = 0; i < writer.nb_elements; i++)
        if (elements[i].type == EBML_BIN && elements[i].priv.bin == private)
            linked++;
    avio_open_dyn_buf(&io);
    int status = ebml_writer_write(&writer, io);
    int size = avio_close_dyn_buf(io, &result);
    printf(" %d %u %d ", status, writer.nb_elements, linked);
    sphere_bytes(private, sizeof(private));
    putchar(' ');
    sphere_bytes(result, size);
    av_free(result);
}
#else
#include "libavutil/log.h"

static char diagnostic[256];
static void log_cb(void *ptr, int level, const char *fmt, va_list args)
{
    size_t at = strlen(diagnostic);
    if (level <= AV_LOG_INFO)
        vsnprintf(diagnostic + at, sizeof(diagnostic) - at, fmt, args);
}
void sphere_bytes(const uint8_t *data, int n)
{
    for (int j = 0; j < n; j++)
        printf("%02x", data[j]);
}
static void finish(void)
{
    fputs(" log=", stdout);
    sphere_bytes((uint8_t *)diagnostic, strlen(diagnostic));
    putchar('\n');
    diagnostic[0] = 0;
}
int main(void)
{
    const uint32_t words[] = { 0, 1, 0xffffffff, 0x80000000, 0x7fffffff, 81921, 0x63f7d115 };
    const int32_t matrices[][9] = {
        { 0 }, {1,0,0,0,1}, {1,0,0,0,-1}, {0,1,0,-1,0}, {0,-1,0,1,0},
        {3,-4,0,4,3,0,17,-81,1}, {3,4,0,4,-3}, {-3,4,0,4,3}, {1,1,0,1,1},
        {1,0,9,0,1}, {1,0,0,0,1,7}, {INT32_MIN, 1,0,-1,INT32_MIN},
        {INT32_MIN, INT32_MIN, 0,INT32_MIN,INT32_MIN}, {-1,0,0,0,-1}
    };
    av_log_set_callback(log_cb);
    for (int k = -2; k <= 7; k++) {
        for (int i = 0; i < sizeof(words)/sizeof(*words); i++) {
            AVSphericalMapping m = {
                .projection = k, .yaw = words[i], .pitch = -words[i], .roll = words[(i + 1) % 7],
                .bound_top = words[i], .bound_bottom = 11, .bound_left = 37, .bound_right = 0xfacebabb,
                .padding = words[(i + 3) % 7]
            };
            for (int vexu = 0; vexu <= 1; vexu++)
                for (int exact = 0; exact <= 1; exact++)
                    for (int mode = 0; mode < 7; mode++) {
                        if (k == -2 && !vexu) continue;
                        printf("mov %d %d %d %d %d", k, i, vexu, exact, mode);
                        mov_sphere_probe(k == -2 ? NULL : &m, vexu, exact, mode);
                        finish();
                    }
            for (int j = -1; j < (int)(sizeof(matrices)/sizeof(*matrices)); j++) {
                printf("mkv %d %d %d", k, i, j);
                mkv_sphere_probe(k == -2 ? NULL : &m, j < 0 ? NULL : matrices[j]);
                finish();
            }
        }
    }
}
#endif
