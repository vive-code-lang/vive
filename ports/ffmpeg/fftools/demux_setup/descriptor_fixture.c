/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#undef HAVE_DOS_PATHS
#define HAVE_DOS_PATHS DESCRIPTOR_DOS_PATHS
#include "ffmpeg.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavutil/display.h"

static const AVCodec enumerated[] = {
    {.name="different-id", .id=AV_CODEC_ID_HEVC, .type=AVMEDIA_TYPE_VIDEO},
    {.name="encoder", .id=AV_CODEC_ID_RAWVIDEO, .type=AVMEDIA_TYPE_VIDEO},
    {.name="different-device", .id=AV_CODEC_ID_RAWVIDEO, .type=AVMEDIA_TYPE_VIDEO},
    {.name="matched-decoder", .id=AV_CODEC_ID_RAWVIDEO, .type=AVMEDIA_TYPE_VIDEO},
};
static int iterations;
static const AVCodec *iterate_codecs(void **cursor)
{
    uintptr_t i = (uintptr_t)*cursor;
    iterations++;
    if (i == FF_ARRAY_ELEMS(enumerated)) return NULL;
    *cursor = (void *)(i + 1);
    return &enumerated[i];
}
static int is_decoder(const AVCodec *codec) { return codec != &enumerated[1]; }
static const AVCodecHWConfig *hardware_config(const AVCodec *codec, int i)
{
    static const AVCodecHWConfig first = {.device_type=AV_HWDEVICE_TYPE_CUDA};
    static const AVCodecHWConfig second = {.device_type=AV_HWDEVICE_TYPE_VIDEOTOOLBOX};
    if (!i) return &first;
    return codec == &enumerated[3] && i == 1 ? &second : NULL;
}
static const char *expected_graph;
static int graph_calls, graph_error, expected_flags;
static int capture_graph(FilterGraph **out, char **text, Scheduler *sch, const OutputFilterOptions *o)
{
    av_assert0(!out && !sch && !strcmp(*text, expected_graph));
    av_assert0(o->flags == expected_flags);
    av_assert0(o->crop_left == 2 && o->crop_right == 3 && o->crop_top == 1 && o->crop_bottom == 2);
    printf("graph flags=%d crop=%d,%d,%d,%d %s\n", o->flags, o->crop_left, o->crop_right,
           o->crop_top, o->crop_bottom, *text);
    graph_calls++;
    if (!graph_error) av_freep(text);
    return graph_error;
}

#define av_codec_iterate iterate_codecs
#define av_codec_is_decoder is_decoder
#define avcodec_get_hw_config hardware_config
#define fg_create capture_graph
#include TARGET_DEMUX_SOURCE
#undef fg_create
#undef avcodec_get_hw_config
#undef av_codec_is_decoder
#undef av_codec_iterate

static SpecifierOptList match_all(SpecifierOpt *item, enum OptionType type)
{
    static char empty[] = "";
    item->specifier = empty;
    av_assert0(!stream_specifier_parse(&item->stream_spec, "", 0, NULL));
    return (SpecifierOptList){ .opt=item, .nb_opt=1, .type=type };
}

static void filenames(void)
{
    static const char *const names[] = {"", ".", "..", "a", "a.b", ".a", "a/../b", "a/", "/a",
        "_../b", "a//b", "AUX", "aux.txt", "CON", "foo/con.png", "AUX/ok", "COM1", "cOM9",
        "COM0", "COM10", "LPT2.wav", "nul.foo", "prn.exe", "x.y/z", "P:R", "a\\b"};
    av_assert0(safe_filename("normal-file_12.txt", 0));
    av_assert0(!safe_filename("../file", 1) && !safe_filename("dir/file", 0));
    av_assert0(safe_filename("dir/file", 1) && safe_filename("dir/", 1));
    av_assert0(is_windows_reserved_device_name("COM9") == !!DESCRIPTOR_DOS_PATHS);
    for (int i = 0; i < FF_ARRAY_ELEMS(names); i++)
        printf("name %d %d %d %d\n", i, is_windows_reserved_device_name(names[i]),
               safe_filename(names[i], 0), safe_filename(names[i], 1));
    for (int c = 1; c < 256; c++) {
        char start[] = {(char)c, 'a', 0};
        char middle[] = {'a', (char)c, 'b', 0};
        char component[] = {'a', '/', (char)c, 'b', 0};
        printf("byte %d %d %d %d %d\n", c, safe_filename(start, 0), safe_filename(middle, 0),
               safe_filename(middle, 1), safe_filename(component, 1));
    }
}

static void codecs(void)
{
    OptionsContext o = {0};
    AVFormatContext *fmt = avformat_alloc_context();
    AVStream *st = avformat_new_stream(fmt, NULL);
    const AVCodec *selected;
    SpecifierOpt explicit = { .u.str = (uint8_t *)"rawvideo" };
    st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
    st->codecpar->codec_id = AV_CODEC_ID_RAWVIDEO;
    iterations = 0;
    av_assert0(!choose_decoder(&o, NULL, fmt, st, HWACCEL_GENERIC, AV_HWDEVICE_TYPE_VIDEOTOOLBOX, &selected));
    av_assert0(selected == &enumerated[3] && iterations == 4);
    printf("hardware selected=%s iterations=%d\n", selected->name, iterations);
    iterations = 0;
    av_assert0(!choose_decoder(&o, NULL, fmt, st, HWACCEL_GENERIC, AV_HWDEVICE_TYPE_VAAPI, &selected));
    av_assert0(selected == avcodec_find_decoder(AV_CODEC_ID_RAWVIDEO) && iterations == 5);
    iterations = 0;
    av_assert0(!choose_decoder(&o, NULL, fmt, st, HWACCEL_AUTO, AV_HWDEVICE_TYPE_VIDEOTOOLBOX, &selected));
    av_assert0(selected == avcodec_find_decoder(AV_CODEC_ID_RAWVIDEO) && !iterations);
    o.codec_names = match_all(&explicit, OPT_TYPE_STRING);
    av_assert0(!choose_decoder(&o, NULL, fmt, st, HWACCEL_GENERIC, AV_HWDEVICE_TYPE_VIDEOTOOLBOX, &selected));
    av_assert0(!strcmp(selected->name, "rawvideo") && !iterations);
    explicit.u.str = (uint8_t *)"pcm_s16le";
    recast_media = 1;
    av_assert0(!choose_decoder(&o, NULL, fmt, st, HWACCEL_NONE, AV_HWDEVICE_TYPE_NONE, &selected));
    av_assert0(st->codecpar->codec_type == AVMEDIA_TYPE_AUDIO && selected->id == AV_CODEC_ID_PCM_S16LE);
    printf("explicit recast=%s type=%d\n", selected->name, st->codecpar->codec_type);
    recast_media = 0;
    stream_specifier_uninit(&explicit.stream_spec);
    avformat_free_context(fmt);
}

static void layouts(void)
{
    for (int channels = 1; channels <= 9; channels++)
        for (int limit = -1; limit <= 10; limit++) {
            AVCodecParameters *par = avcodec_parameters_alloc();
            InputStream ist = {0};
            par->ch_layout.order = AV_CHANNEL_ORDER_UNSPEC;
            par->ch_layout.nb_channels = channels;
            int result = guess_input_channel_layout(&ist, par, limit);
            if (channels > limit)
                av_assert0(!result && par->ch_layout.order == AV_CHANNEL_ORDER_UNSPEC);
            printf("layout %d %d %d %d\n", channels, limit, result, par->ch_layout.order);
            avcodec_parameters_free(&par);
        }
}

static void matrices(void)
{
    const double angles[] = { -90.0, -0.0, 0.0, 31.25, 90.0, 180.0 };
    for (int i = -1; i < (int)FF_ARRAY_ELEMS(angles); i++)
        for (int h = -1; h <= 1; h++)
            for (int v = -1; v <= 1; v++) {
                AVFormatContext *fmt = avformat_alloc_context();
                AVStream *st = avformat_new_stream(fmt, NULL);
                DemuxStream ds = {0};
                OptionsContext o = {0};
                SpecifierOpt opt[3] = {0};
                ds.ist.st = st;
                if (i >= 0) { opt[0].u.dbl = angles[i]; o.display_rotations = match_all(&opt[0], OPT_TYPE_DOUBLE); }
                if (h >= 0) { opt[1].u.i = h; o.display_hflips = match_all(&opt[1], OPT_TYPE_INT); }
                if (v >= 0) { opt[2].u.i = v; o.display_vflips = match_all(&opt[2], OPT_TYPE_INT); }
                av_assert0(!add_display_matrix_to_stream(&o, fmt, &ds.ist));
                if (i == -1 && h == -1 && v == -1) {
                    av_assert0(!ds.force_display_matrix && !st->codecpar->nb_coded_side_data);
                } else {
                    int32_t expected[9];
                    av_display_rotation_set(expected, i < 0 ? -0.0 : -angles[i]);
                    av_display_matrix_flip(expected, h > 0, v > 0);
                    av_assert0(ds.force_display_matrix && st->codecpar->nb_coded_side_data == 1);
                    av_assert0(st->codecpar->coded_side_data->type == AV_PKT_DATA_DISPLAYMATRIX);
                    av_assert0(!memcmp(expected, st->codecpar->coded_side_data->data, sizeof(expected)));
                }
                printf("matrix %d %d %d %d\n", i, h, v, ds.force_display_matrix);
                for (int j = 0; j < 3; j++) stream_specifier_uninit(&opt[j].stream_spec);
                avformat_free_context(fmt);
            }
}

static void tiles(void)
{
    Demuxer d = {0};
    AVFormatContext *ctx = d.f.ctx = avformat_alloc_context();
    AVStreamGroup *stg = avformat_stream_group_create(ctx, AV_STREAM_GROUP_PARAMS_TILE_GRID, NULL);
    AVStreamGroupTileGrid *tg = stg->params.tile_grid;
    FilterGraph synthetic = {0};
    FilterGraph *registered[] = {&synthetic};
    OptionsContext o = {0};
    SpecifierOpt crop = {.u.str=(uint8_t *)"0"};
    InputStreamGroup object = {.stg=stg};
    d.f.index = 4;
    expected_graph = "[4:g:0:2][4:g:0:0][4:g:0:1]xstack=inputs=3:layout=0_0|12_0|0_8:fill=0x102030@0x40[4:g:0]";
    tg->nb_tiles = 1;
    av_assert0(!istg_parse_tile_grid(&o, &d, &object) && !graph_calls && !object.fg);
    tg->nb_tiles = 3;
    tg->offsets = av_calloc(3, sizeof(*tg->offsets));
    av_assert0(tg->offsets);
    tg->offsets[0].idx = 2;
    tg->offsets[1].horizontal = 12;
    tg->offsets[2].idx = 1;
    tg->offsets[2].vertical = 8;
    tg->coded_width=24; tg->coded_height=16; tg->width=19; tg->height=13;
    tg->horizontal_offset=2; tg->vertical_offset=1;
    memcpy(tg->background, "\x10\x20\x30\x40", 4);
    filtergraphs = registered;
    nb_filtergraphs = 1;
    expected_flags = OFILTER_FLAG_CROP | OFILTER_FLAG_AUTOROTATE;
    av_assert0(!istg_add(&o, &d, stg));
    av_assert0(graph_calls == 1 && d.f.stream_groups[0]->fg == &synthetic && synthetic.is_internal);
    o.apply_cropping = match_all(&crop, OPT_TYPE_STRING);
    stream_specifier_uninit(&crop.stream_spec);
    av_assert0(!stream_specifier_parse(&crop.stream_spec, "g:0", 0, NULL));
    expected_flags = OFILTER_FLAG_AUTOROTATE;
    graph_error = AVERROR(EIO);
    av_assert0(istg_parse_tile_grid(&o, &d, &object) == AVERROR(EIO) && graph_calls == 2);
    crop.u.str = (uint8_t *)"bad-crop";
    av_assert0(istg_parse_tile_grid(&o, &d, &object) == AVERROR(EINVAL) && graph_calls == 2);
    stream_specifier_uninit(&crop.stream_spec);
    istg_free(&d.f.stream_groups[0]); istg_free(&d.f.stream_groups[0]);
    av_freep(&d.f.stream_groups);
    avformat_free_context(ctx);
    filtergraphs=NULL; nb_filtergraphs=0;
}

static char statistics[1024];
static void capture_stats(void *ctx, int level, const char *fmt, va_list args)
{
    if (level == AV_LOG_VERBOSE) {
        size_t used = strlen(statistics);
        vsnprintf(statistics + used, sizeof(statistics) - used, fmt, args);
    }
}

static void close_and_report(void)
{
    Demuxer *d = demux_alloc();
    d->f.ctx = avformat_alloc_context();
    d->f.ctx->url = av_strdup("fixture");
    Decoder decoder = {.frames_decoded=7, .decode_errors=2, .samples_decoded=99};
    for (int i=0; i<4; i++) {
        AVStream *st = avformat_new_stream(d->f.ctx, NULL);
        DemuxStream *ds = demux_stream_alloc(d, st);
        ds->ist.par = avcodec_parameters_alloc();
        ds->ist.par->codec_type = i==3 ? AVMEDIA_TYPE_ATTACHMENT : i==1 ? AVMEDIA_TYPE_AUDIO : AVMEDIA_TYPE_VIDEO;
        ds->discard = i==2;
        ds->nb_packets = i==0 ? UINT64_MAX : 3;
        ds->data_size = i==0 ? UINT64_MAX-1 : 5;
        if (i == 1) { ds->decoding_needed=1; ds->ist.decoder=&decoder; }
    }
    av_assert0(ist_find_unused(AVMEDIA_TYPE_VIDEO) == d->f.streams[2]);
    d->f.streams[2]->user_set_discard = AVDISCARD_ALL;
    av_assert0(!ist_find_unused(AVMEDIA_TYPE_VIDEO));
    av_log_set_callback(capture_stats);
    demux_final_stats(d);
    av_log_set_callback(av_log_default_callback);
    av_assert0(strstr(statistics,"2 packets (3 bytes) demuxed"));
    av_assert0(strstr(statistics,"7 frames decoded; 2 decode errors (99 samples)"));
    av_assert0(!strstr(statistics,"Input stream #0:2") && !strstr(statistics,"Input stream #0:3"));
    fputs(statistics, stdout);
    d->f.streams[1]->decoder=NULL;
    d->pkt_heartbeat=av_packet_alloc();
    ifile_close(&input_files[0]);
    av_assert0(!input_files[0]);
    ifile_close(&input_files[0]);
    av_freep(&input_files);nb_input_files=0;
}

int main(void)
{
    av_log_set_level(AV_LOG_ERROR);
    filenames();
    codecs();
    layouts();
    matrices();
    tiles();
    close_and_report();
    return 0;
}
