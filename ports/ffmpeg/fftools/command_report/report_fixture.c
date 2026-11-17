/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ffmpeg.h"
#include "ffmpeg_mux.h"
#include "libavutil/avassert.h"
int report_original_main(int, char **);
static int close_status;
static int fixture_close(AVIOContext **pb)
{
    int rc = avio_closep(pb);
    return rc < 0 ? rc : close_status;
}
static int fixture_simple(const FilterGraph *fg) { return fg->index == 0; }
#define avio_closep fixture_close
#define main report_original_main
#define filtergraph_is_simple fixture_simple
#include FFTOOLS_FIXTURE_UNIT
#undef main

static void observe(void *context, int level, const char *format, va_list args) { vprintf(format, args); }

static void open_progress(char *path)
{
    int fd = mkstemp(path);
    av_assert0(fd >= 0);
    close(fd);
    av_assert0(!avio_open2(&progress_avio, path, AVIO_FLAG_WRITE, NULL, NULL));
}

static size_t dump_progress(const char *path)
{
    FILE *f = fopen(path, "rb");
    size_t size = 0;
    av_assert0(f);
    for (int ch; (ch = fgetc(f)) != EOF; size++)
        putchar(ch);
    fclose(f);
    unlink(path);
    return size;
}

static void oversized_report(void)
{
    Muxer mux = {0};
    OutputFile *files[] = { &mux.of };
    OutputStream streams[120] = {0};
    OutputStream *pointers[FF_ARRAY_ELEMS(streams)];
    output_files = files;
    nb_output_files = 1;
    mux.of.nb_streams = FF_ARRAY_ELEMS(streams);
    mux.of.streams = pointers;
    for (int i = 0; i < mux.of.nb_streams; i++) {
        pointers[i] = &streams[i];
        streams[i].file = &mux.of;
        streams[i].index = i;
        streams[i].type = AVMEDIA_TYPE_VIDEO;
    }
    char filename[] = "/tmp/ffmpeg-long-progress-XXXXXX";
    open_progress(filename);
    close_status = 0;
    print_stats = 0;
    print_report(1, 0, 2000000, 1000000);
    puts("oversized script begins");
    size_t bytes = dump_progress(filename);
    printf("\noversized script bytes=%zu streams=%zu\n", bytes, FF_ARRAY_ELEMS(streams));
}

static void mapping(MuxStream *streams)
{
    FilterGraph graphs[] = { { .index = 0 }, { .index = 1 }, { .index = 2 } };
    InputFilter nodes[] = { { .name = "simple", .graph = &graphs[0] },
                            { .name = "complex:one", .graph = &graphs[1] },
                            { .name = "complex:two", .graph = &graphs[2] } };
    InputFilter *filters[] = { &nodes[0], &nodes[1], &nodes[2] };
    OutputFilter sink = { .name = "out", .graph = &graphs[1] };
    AVCodec custom = { .name = "vendor-encoder", .id = AV_CODEC_ID_MPEG4 };
    AVCodec unknown = { .name = "unknown-decoder", .id = AV_CODEC_ID_NONE };
    AVCodecContext ctx = { .codec = &custom };
    Encoder enc = { .enc_ctx = &ctx };
    InputFile file = {0};
    InputFile *files[] = { &file };
    InputStream source = { .file = &file, .filters = filters, .nb_filters = 3 };
    InputStream *inputs[] = { &source };
    input_files = files;
    nb_input_files = 1;
    file.streams = inputs;
    file.nb_streams = 1;
    for (int i = 0; i < 3; i++) streams[i].ost.ist = &source;
    streams[0].ost.enc = &enc;
    streams[1].ost.enc = NULL;
    streams[1].ost.filter = NULL;
    char attachment[] = "cover image";
    streams[2].ost.attachment_filename = attachment;
    for (int i = 0; i < 5; i++) {
        nb_filtergraphs = i <= 1 ? 1 : 3;
        source.dec = i == 0 ? NULL : i == 1 ? &unknown : avcodec_find_decoder(AV_CODEC_ID_MPEG4);
        ctx.codec = i == 3 ? avcodec_find_encoder(AV_CODEC_ID_MPEG4) : &custom;
        streams[0].ost.filter = i == 4 ? &sink : NULL;
        print_stream_maps();
    }
    input_files = NULL;
    nb_input_files = 0;
}

int main(void)
{
    Muxer mux[2] = {0};
    MuxStream streams[3] = {0};
    Encoder encoder = {0};
    OutputFilter filter = {0};
    OutputFile *files[] = { &mux[0].of, &mux[1].of };
    OutputStream *one[] = { &streams[0].ost, &streams[1].ost };
    OutputStream *two[] = { &streams[2].ost };
    output_files = files;
    nb_output_files = 2;
    for (int i = 0; i < 2; i++) {
        mux[i].of.index = i;
        mux[i].of.streams = i ? two : one;
        mux[i].of.nb_streams = i ? 1 : 2;
        for (int j = 0; j < mux[i].of.nb_streams; j++) {
            OutputStream *ost = mux[i].of.streams[j];
            ost->file = &mux[i].of;
            ost->index = j;
            ost->type = !i && !j ? AVMEDIA_TYPE_AUDIO : AVMEDIA_TYPE_VIDEO;
        }
    }
    streams[1].ost.enc = &encoder;
    streams[1].ost.filter = &filter;
    atomic_store(&streams[1].ost.quality, 255);
    atomic_store(&streams[1].ost.packets_written, 21);
    atomic_store(&filter.nb_frames_dup, 3);
    atomic_store(&filter.nb_frames_drop, 5);
    av_log_set_callback(observe);
    const int64_t start = 6000000;
    print_stats = 0;
    print_report(0, start, start, 0);
    char filename[] = "/tmp/ffmpeg-progress-XXXXXX";
    open_progress(filename);
    atomic_store(&mux[0].last_filesize, -1);
    stats_period = 500000;
    print_stats = -1;
    for (int i = 0; i <= 2; i++) {
        atomic_store(&nb_output_dumped, i);
        print_report(0, start, start, AV_NOPTS_VALUE);
    }
    const int64_t deltas[] = { 499999, 500000, 1000000, 1000001, 1500000, 2100000,
                               3100000, 63000000, 3605000123, -1250000, 0 };
    const int64_t times[] = { -78901, 0, 2, -15, 99000, 1123456,
                              AV_NOPTS_VALUE, 3888123987, -1000111, 2000000, 0 };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(deltas); i++) {
        atomic_store(&mux[0].last_filesize, i == 1 ? 0 : (i + 1) * 5333);
        copy_ts = i >= 2;
        print_report(0, start, start + deltas[i], times[i]);
    }
    close_status = AVERROR(EIO);
    print_report(1, start, start - 1250000, 2000000);
    av_assert0(!progress_avio);
    puts("script begins");
    dump_progress(filename);
    puts("script ends");
    for (int i = 0; i < 5; i++) {
        print_stats = i & 1 ? 1 : 0;
        av_log_set_level(AV_LOG_WARNING);
        copy_ts = 0;
        if (i == 2) {
            streams[1].ost.type = AVMEDIA_TYPE_AUDIO;
            streams[2].ost.type = AVMEDIA_TYPE_AUDIO;
        }
        atomic_store(&mux[0].last_filesize, i == 3 ? -1 : 471);
        print_report(1, start, start + i * 1000000, times[i]);
    }
    /* Keep the first frame rate on both sides of the 9.95 formatting
       boundary, including elapsed times that round to the same float. */
    streams[1].ost.type = AVMEDIA_TYPE_VIDEO;
    print_stats = -1;
    const int64_t elapsed[] = { -1, 0, 999999, 1000000, 1000001, 19999999, 20000000, 20000001 };
    const uint64_t counts[] = { 0, 1, 10, 199, (UINT64_C(1) << 53) + 1 };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(elapsed); i++)
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(counts); j++) {
            atomic_store(&streams[1].ost.packets_written, counts[j]);
            atomic_store(&mux[0].last_filesize, j % 2 ? (INT64_C(1) << 57) + 1 : 0);
            print_report(1, start, start + elapsed[i], times[j]);
        }
    mapping(streams);
    oversized_report();
    return 0;
}
