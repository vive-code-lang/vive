/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavutil/adler32.h"
#include "libavutil/avassert.h"
#include "libavutil/opt.h"

/* Record the whole response area: a short get_duration buffer receives a
 * truncated, terminated string, while malformed commands leave it alone. */
static void command(AVFilterContext *source, const char *name, const char *args,
                    int size, int expected, int null_response)
{
    unsigned char response[24];
    int rc;
    memset(response, 0x5a, sizeof(response));
    rc = avfilter_process_command(source, name, args,
                                  null_response ? NULL : (char *)response, size, 0);
    av_assert0(rc == expected);
    printf("%s %d ", name, rc);
    for (unsigned i = 0; i < sizeof(response); i++)
        printf("%02x", response[i]);
    putchar('\n');
}

static int receive(AVFilterContext *sink, AVFrame *frame)
{
    int rc = av_buffersink_get_frame(sink, frame);
    if (rc >= 0) {
        av_assert0(frame->format == AV_SAMPLE_FMT_S16 && frame->sample_rate == 8000 &&
                   frame->ch_layout.nb_channels == 1 && frame->nb_samples > 0);
        printf("frame %"PRId64" %d %08"PRIx32"\n", frame->pts, frame->nb_samples,
               av_adler32_update(0, frame->data[0], frame->nb_samples * 2));
        av_frame_unref(frame);
    }
    return rc;
}

int main(int argc, char **argv)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    const AVFilter *reader = avfilter_get_by_name("amovie");
    AVFilterContext *source, *sink;
    AVFrame *frame = av_frame_alloc();
    int rc, ignored, hex_width = 0;
    av_assert0(argc == 2 && graph && reader && frame);
    graph->nb_threads = 1;
    source = avfilter_graph_alloc_filter(graph, reader, "reader");
    av_assert0(source && av_opt_set(source, "filename", argv[1], AV_OPT_SEARCH_CHILDREN) >= 0);
    av_assert0(avfilter_init_str(source, NULL) >= 0);
    av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"),
                                           "sink", NULL, NULL, graph) >= 0);
    av_assert0(avfilter_link(source, 0, sink, 0) >= 0 && avfilter_graph_config(graph, NULL) >= 0);

    command(source, "get_duration", NULL, 24, 0, 0);
    command(source, "get_duration", " \t\n", 8, 0, 0);  /* "1500000" and NUL */
    command(source, "get_duration", "", 7, AVERROR(EINVAL), 0);
    command(source, "get_duration", "", 1, AVERROR(EINVAL), 0);
    command(source, "get_duration", "", 0, AVERROR(EINVAL), 0);
    command(source, "get_duration", "", 24, AVERROR(EINVAL), 1);
    command(source, "get_duration", " extra", 24, AVERROR(EINVAL), 0);
    command(source, "unknown", "", 24, AVERROR(ENOSYS), 0);
    command(source, "seek", "0|1", 24, AVERROR(EINVAL), 0);
    command(source, "seek", "-1|0|1x", 24, AVERROR(EINVAL), 0);
    command(source, "seek", "-1|7 |1", 24, AVERROR(EINVAL), 0);
    command(source, "seek", "x|0|0", 24, AVERROR(EINVAL), 0);
    sscanf("0x", "%i%n", &ignored, &hex_width);
    command(source, "seek", "0x|0|0", 24, hex_width == 2 ? 0 : AVERROR(EINVAL), 0);

    av_assert0(receive(sink, frame) >= 0);
    command(source, "seek", " -0x1| 0X3d090| 01 \t", 24, 0, 0);
    av_assert0(receive(sink, frame) >= 0);
    command(source, "seek", "0|010|0", 24, 0, 0);
    av_assert0(receive(sink, frame) >= 0);
    while ((rc = receive(sink, frame)) >= 0) {}
    av_assert0(rc == AVERROR_EOF && receive(sink, frame) == AVERROR_EOF);
    command(source, "get_duration", "", 24, 0, 0);
    av_frame_free(&frame);
    avfilter_graph_free(&graph);
    return ferror(stdout) != 0;
}
