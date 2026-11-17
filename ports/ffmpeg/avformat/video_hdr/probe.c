/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <math.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/avio_internal.h"
#include "libavutil/ambient_viewing_environment.h"
#include "libavutil/mastering_display_metadata.h"
#include "libavutil/mem.h"

void hdr_mov_reads(void);
void hdr_mov_writes(void);
void hdr_mkv_reads(void);
void hdr_mkv_writes(void);
void hdr_hex(const void *data, size_t size);

#if defined(HDR_MOV_WRITE) || defined(HDR_MKV_WRITE)
typedef struct Fixture {
    AVMasteringDisplayMetadata master;
    AVContentLightMetadata light;
    AVAmbientViewingEnvironment ambient;
    AVPacketSideData side[3];
    AVCodecParameters par;
} Fixture;

static void fixture(Fixture *f, unsigned mask, int i)
{
    const int numerators[] = { 0, 1, 65537, -73, INT_MAX, INT_MIN };
    const int denominators[] = { 1, 65536, 3, 9, 10000, 0 };
    memset(f, 0, sizeof(*f));
    for (int j = 0; j < 6; j++)
        f->master.display_primaries[j/2][j%2] =
            (AVRational){ numerators[(i + j) % 6], denominators[(i + j + 1) % 6] };
    f->master.white_point[0] = (AVRational){ 7919, 65536 };
    f->master.white_point[1] = (AVRational){ i + 2, 17 };
    f->master.max_luminance = (AVRational){ numerators[i % 6], denominators[i % 6] };
    f->master.min_luminance = (AVRational){ i + 3, 13 };
    f->master.has_primaries = i & 1;
    f->master.has_luminance = i & 2;
    f->light = (AVContentLightMetadata){ .MaxCLL = i & 1 ? 0 : 0x89765, .MaxFALL = i * 2197U };
    f->ambient = (AVAmbientViewingEnvironment){ { numerators[i % 6], denominators[i % 6] }, { 10 + i, 19 }, { 3, 11 } };
    f->par.coded_side_data = f->side;
    if (mask & 1)
        f->side[f->par.nb_coded_side_data++] = (AVPacketSideData){
            .type = AV_PKT_DATA_MASTERING_DISPLAY_METADATA, .size = sizeof(f->master), .data = (uint8_t *)&f->master };
    if (mask & 2)
        f->side[f->par.nb_coded_side_data++] = (AVPacketSideData){
            .type = AV_PKT_DATA_CONTENT_LIGHT_LEVEL, .size = sizeof(f->light), .data = (uint8_t *)&f->light };
    if (mask & 4)
        f->side[f->par.nb_coded_side_data++] = (AVPacketSideData){
            .type = AV_PKT_DATA_AMBIENT_VIEWING_ENVIRONMENT, .size = sizeof(f->ambient), .data = (uint8_t *)&f->ambient };
    f->par.color_trc = (i * 7) % 31;
    f->par.color_space = (i * 4) % 27;
    f->par.color_primaries = (i * 3) % 29;
    f->par.color_range = i % 5;
    f->par.chroma_location = i % 8;
}
#endif

#if defined(HDR_MOV_READ)
#include "libavformat/mov.c"
static void read_atom(int op, int declared, unsigned physical, int seed, int flags)
{
    static int (*const read[])(MOVContext *, AVIOContext *, MOVAtom) = {
        mov_read_smdm, mov_read_mdcv, mov_read_coll, mov_read_clli, mov_read_amve
    };
    AVFormatContext *fc = avformat_alloc_context();
    AVStream *st = flags == 4 ? NULL : avformat_new_stream(fc, NULL);
    MOVStreamContext sc = { 0 };
    MOVContext c = { .fc = fc };
    MOVAtom atom = { .size = declared };
    FFIOContext io;
    uint8_t data[32];

    for (int j = 0; j < sizeof(data); j++)
        data[j] = (unsigned)(j * 37 + seed);
    data[0] = flags == 5 ? 5 : 0;
    ffio_init_read_context(&io, data, physical);
    if (st) st->priv_data = &sc;
    if (flags == 1 || flags == 3) {
        sc.mastering = av_mastering_display_metadata_alloc_size(&sc.mastering_size);
        sc.coll = av_content_light_metadata_alloc(&sc.coll_size);
        sc.ambient = av_ambient_viewing_environment_alloc(&sc.ambient_size);
        sc.mastering->display_primaries[2][1].num = 871;
        sc.coll->MaxCLL = 652;
        sc.ambient->ambient_light_x.num = 741;
    }
    if (flags == 2 || flags == 3) av_max_alloc(0);
    printf("mr %d %d %u %d ", op, declared, physical, flags);
    int ret = read[op](&c, &io.pub, atom);
    av_max_alloc(SIZE_MAX);
    printf("%d %"PRId64" %d %d %zu %zu %zu ", ret, avio_tell(&io.pub), io.pub.eof_reached,
           io.pub.error, sc.mastering_size, sc.coll_size, sc.ambient_size);
    if (sc.mastering) hdr_hex(sc.mastering, sc.mastering_size);
    if (sc.coll) hdr_hex(sc.coll, sc.coll_size);
    if (sc.ambient) hdr_hex(sc.ambient, sc.ambient_size);
    putchar('\n');
    av_free(sc.mastering);
    av_free(sc.coll);
    av_free(sc.ambient);
    if (st) st->priv_data = NULL;
    avformat_free_context(fc);
}
void hdr_mov_reads(void)
{
    const int sizes[] = { -1, 0, 3, 4, 5, 6, 8, 23, 24, 28, 1024 };
    for (int op = 0; op < 5; op++)
        for (int i = 0; i < FF_ARRAY_ELEMS(sizes); i++)
            for (int n = 0; n <= 32; n += 4)
                for (int flags = 0; flags < 6; flags++)
                    read_atom(op, sizes[i], n, i, flags);
}
#elif defined(HDR_MOV_WRITE)
#include "libavformat/movenc.c"
void hdr_mov_writes(void)
{
    for (int mask = 0; mask < 8; mask++) {
        for (int i = 0; i < 18; i++) {
            Fixture f;
            AVIOContext *io;
            uint8_t *data;
            fixture(&f, mask, i);
            AVStream stream = { .codecpar = &f.par };
            MOVTrack t = { .st = &stream };
            avio_open_dyn_buf(&io);
            int l = mov_write_clli_tag(io, &t);
            int m = mov_write_mdcv_tag(io, &t);
            int a = mov_write_amve_tag(io, &t);
            int n = avio_close_dyn_buf(io, &data);
            printf("mw %d %d %d %d %d ", mask, i, l, m, a);
            hdr_hex(data, n);
            putchar('\n');
            av_free(data);
        }
    }
}
#elif defined(HDR_MKV_READ)
#include "libavformat/matroskadec.c"
static void read_color(int i, unsigned limit_id, size_t limit, int prior)
{
    const double values[] = { 0., -0., 0.1, -0.2, 0.7, INFINITY, NAN, -INFINITY, 0x1p-1022 };
    AVFormatContext *fc = avformat_alloc_context();
    AVStream *st = avformat_new_stream(fc, NULL);
    AVCodecParameters *p = st->codecpar;
    MatroskaTrack track = { 0 };
    MatroskaTrackVideoColor c = { 0 };
    MatroskaMasteringMeta *m = &c.mastering_meta;
    double v[8];

    track.video.color.elem = &c;
    track.video.color.nb_elem = i % 19 != 0;
    for (int j = 0; j < 8; j++) v[j] = (j + 2) / (double)(i + 10);
    if (i & 1) v[(i / 2) % 8] = values[(i / 3) % FF_ARRAY_ELEMS(values)];
    m->r_x = v[0]; m->r_y = v[1];
    m->g_x = v[2]; m->g_y = v[3];
    m->b_x = v[4]; m->b_y = v[5];
    m->white_x = v[6]; m->white_y = v[7];
    m->max_luminance = i % 3 ? 1000.0 : values[i % 9];
    m->min_luminance.el.f = values[(i / 4) % 9];
    m->min_luminance.count = i % 4 != 1;
    c.matrix_coefficients = i % 7;
    c.primaries = i % 8;
    c.transfer_characteristics = i % 5;
    c.range = i % 4;
    c.chroma_siting_horz = (i / 4) % 4;
    c.chroma_siting_vert = i % 4;
    c.max_cll = i & 2 ? 0 : (uint64_t)i << 28;
    c.max_fall = i & 4 ? 0 : 808;
    p->color_space = AVCOL_SPC_BT2020_CL;
    p->color_primaries = AVCOL_PRI_BT2020;
    p->color_trc = AVCOL_TRC_SMPTE2084;
    p->color_range = AVCOL_RANGE_JPEG;
    if (prior) {
        AVPacketSideData *existing = av_packet_side_data_new(&p->coded_side_data, &p->nb_coded_side_data,
                                                             AV_PKT_DATA_STRINGS_METADATA, 16, 0);
        memset(existing->data, 0x5d, existing->size);
    }

    av_max_alloc(limit);
    int status = mkv_parse_video_color(st, &track);
    av_max_alloc(SIZE_MAX);
    printf("kr %d %u %d %d %d %d %d %d %d %d", i, limit_id, prior, status, p->color_space,
           p->color_primaries, p->color_trc, p->color_range, p->chroma_location, p->nb_coded_side_data);
    for (int j = 0; j < p->nb_coded_side_data; j++) {
        const AVPacketSideData *sd = &p->coded_side_data[j];
        printf(" %d:", sd->type);
        hdr_hex(sd->data, sd->size);
    }
    putchar('\n');
    avformat_free_context(fc);
}
void hdr_mkv_reads(void)
{
    const size_t limits[] = { 0, 7, 16, 32, sizeof(AVMasteringDisplayMetadata), SIZE_MAX };
    for (int i = 0; i < 96; i++)
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(limits); j++)
            for (int prior = 0; prior < 2; prior++)
                read_color(i, j, limits[j], prior);
}
#elif defined(HDR_MKV_WRITE)
#include "libavformat/matroskaenc.c"
void hdr_mkv_writes(void)
{
    for (int mask = 0; mask < 8; mask++) {
        for (int i = 0; i < 30; i++) {
            Fixture f;
            AVIOContext *io;
            uint8_t *data;
            EBML_WRITER(MAX_VIDEO_COLOR_ELEMS + 1);
            fixture(&f, mask, i);
            AVStream stream = { .codecpar = &f.par };
            avio_open_dyn_buf(&io);
            ebml_writer_open_master(&writer, MATROSKA_ID_TRACKVIDEO);
            mkv_write_video_color(&writer, &stream, &f.par);
            ebml_writer_close_master(&writer);
            int status = ebml_writer_write(&writer, io);
            int n = avio_close_dyn_buf(io, &data);
            printf("kw %d %d %d %u ", mask, i, status, writer.nb_elements);
            hdr_hex(data, n);
            putchar('\n');
            av_free(data);
        }
    }
}
#else
static void log_capture(void *p, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        printf("[%d]", level);
        vprintf(format, args);
    }
}
void hdr_hex(const void *raw, size_t size)
{
    const uint8_t *p = raw;
    for (size_t i = 0; i < size; i++) printf("%02x", p[i]);
}
int main(void)
{
    av_log_set_callback(log_capture);
    hdr_mov_reads();
    hdr_mov_writes();
    hdr_mkv_reads();
    hdr_mkv_writes();
}
#endif
