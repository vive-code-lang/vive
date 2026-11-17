/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/avio_internal.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/spherical.h"
#include "libavutil/stereo3d.h"

int probe_mov(int, int, int, uint64_t, const uint8_t *, int);
int probe_mkv(int, uint64_t, const uint64_t *, uint8_t *, int);

#if defined(SPHERE_MOV_PROBE) || defined(SPHERE_MKV_PROBE)
static void describe(const AVSphericalMapping *map)
{
    if (!map) { fputs(" no-sphere", stdout); return; }
    printf(" sphere %d %d %d %d %u %u %u %u %u", map->projection, map->yaw,
           map->pitch, map->roll, map->bound_left, map->bound_top, map->bound_right,
           map->bound_bottom, map->padding);
}
#endif

#if defined(SPHERE_MOV_PROBE)
static void *watched_mapping;
static int released_mapping;
static void watch_free(void *pointer)
{
    if (pointer && pointer == watched_mapping) released_mapping++;
    av_free(pointer);
}
#define av_free(p) watch_free(p)
#include "libavformat/mov.c"
#undef av_free
int probe_mov(int op, int flags, int limit, uint64_t declared, const uint8_t *input, int size)
{
    AVFormatContext *f = avformat_alloc_context();
    AVStream *st = flags & 1 ? NULL : avformat_new_stream(f, NULL);
    MOVContext mov = {.fc = f};
    MOVStreamContext sc = {0};
    MOVAtom atom = {.size = (int64_t)declared};
    FFIOContext io;
    ffio_init_read_context(&io, input, size);
    if (st) st->priv_data = &sc;
    if (flags & 2) sc.spherical = av_spherical_alloc(&sc.spherical_size);
    if (flags & 4) sc.stereo3d = av_stereo3d_alloc_size(&sc.stereo3d_size);
    watched_mapping = flags & 8 ? sc.spherical : NULL;
    released_mapping = 0;
    if (limit >= 0) av_max_alloc(limit);
    int ret;
    if (op == 'S')
        ret = mov_read_sv3d(&mov, &io.pub, atom);
    else if (op == 'V')
        ret = mov_read_vexu_proj(&mov, &io.pub, atom);
    else
        ret = mov_parse_uuid_spherical(&sc, &io.pub, declared);
    av_max_alloc(SIZE_MAX);
    printf("result %d cursor %"PRId64" eof %d err %d sizes %zu %zu", ret,
           avio_tell(&io.pub), io.pub.eof_reached, io.pub.error, sc.spherical_size, sc.stereo3d_size);
    describe(sc.spherical);
    if (sc.stereo3d) printf(" stereo %d", sc.stereo3d->type);
    if (flags & 8) {
        printf(" released %d", released_mapping);
        if (!released_mapping && watched_mapping != sc.spherical)
            av_free(watched_mapping);
    }
    watched_mapping = NULL;
    av_freep(&sc.stereo3d); av_freep(&sc.spherical);
    if (st) st->priv_data = NULL;
    avformat_free_context(f);
    return ret;
}
#elif defined(SPHERE_MKV_PROBE)
#include "libavformat/matroskadec.c"
int probe_mkv(int limit, uint64_t kind, const uint64_t angles[3], uint8_t *input, int size)
{
    AVFormatContext *f = avformat_alloc_context();
    AVStream *st = avformat_new_stream(f, NULL);
    MatroskaTrack track = {0};
    MatroskaTrackVideoProjection *p = &track.video.projection;
    p->private.data = input; p->private.size = size; p->type = kind;
    memcpy(&p->yaw, angles, 8); memcpy(&p->pitch, angles+1, 8); memcpy(&p->roll, angles+2, 8);
    if (limit >= 0) av_max_alloc(limit);
    int ret = mkv_parse_video_projection(st, &track, f);
    av_max_alloc(SIZE_MAX);
    printf("result %d side %d", ret, st->codecpar->nb_coded_side_data);
    for (int i = 0; i < st->codecpar->nb_coded_side_data; i++) {
        const AVPacketSideData *sd = &st->codecpar->coded_side_data[i];
        printf(" entry %d %zu", sd->type, sd->size);
        if (sd->type == AV_PKT_DATA_SPHERICAL)
            describe((const AVSphericalMapping *)sd->data);
        else if (sd->type == AV_PKT_DATA_DISPLAYMATRIX)
            for (int j = 0; j < 9; j++) printf(" %08"PRIx32, ((const uint32_t *)sd->data)[j]);
    }
    avformat_free_context(f);
    return ret;
}
#else
static void capture(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        printf("log %d ", level);
        vprintf(fmt, args);
    }
}

int main(void)
{
    uint8_t h[44];
    av_log_set_callback(capture);
    while (fread(h, 1, sizeof(h), stdin) == sizeof(h)) {
        int op = h[0], flags = h[1], limit = (int32_t)AV_RB32(h + 4);
        uint64_t declared = AV_RB64(h + 8), v[3] = {AV_RB64(h + 16), AV_RB64(h + 24), AV_RB64(h + 32)};
        unsigned size = AV_RB32(h + 40);
        uint8_t *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!data || fread(data, 1, size, stdin) != size) return 2;
        if (op == 'M') probe_mkv(limit, declared, v, data, size);
        else probe_mov(op, flags, limit, declared, data, size);
        puts("\nEND");
        av_free(data);
    }
    return ferror(stdin) || ferror(stdout);
}
#endif
