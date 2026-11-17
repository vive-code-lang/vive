/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Drive graph reconfiguration, formatter faults and AVIO error propagation
 * through graphprint.h's two entry points. */
#include "libavformat/avio.h"
#include "libavutil/avassert.h"

static int close_error;
static int failing_close(AVIOContext **pb)
{
    if (close_error)
        (*pb)->error = close_error;
    return avio_closep(pb);
}
#define avio_closep failing_close
#include FFTOOLS_FIXTURE_UNIT
#undef avio_closep

static int warnings, log_reports;
static void capture(void *context, int level, const char *fmt, va_list args)
{
    (void)context;
    if (level <= AV_LOG_ERROR) {
        vprintf(fmt, args);
        warnings++;
    }
    if (!strcmp(fmt, "%s    %c"))
        log_reports++;
}

int main(void)
{
    char dash[] = "-", unknown[] = "unknown-formatter", json[] = "json";
    char missing[] = "missing-graph-directory/report.json", devnull[] = "/dev/null";
    av_log_set_callback(capture);
    FilterGraph fg = { .graph_desc = "first", .index = 7 };
    FilterGraph *graphs[] = { &fg };
    AVFilterGraph *filters = avfilter_graph_alloc();
    AVFilterContext *node = avfilter_graph_alloc_filter(filters, avfilter_get_by_name("null"),
                                                        "az09AZ-_\xc3\xa9+.Z");
    InputFilter entry = { .index = 6, .filter = node, .linklabel = "out-a", .type = AVMEDIA_TYPE_VIDEO };
    InputFilter *entries[] = { &entry };
    fg.inputs = entries;
    fg.nb_inputs = 1;
    av_assert0(node);
    print_graphs_format = NULL;
    av_assert0(!print_filtergraph(&fg, NULL));
    av_assert0(fg.graph_print_buf.len && strstr(fg.graph_print_buf.str, "G0_az09AZ______Z"));
    fg.graph_desc = "second";
    av_assert0(!print_filtergraph(&fg, NULL));
    av_assert0(strstr(fg.graph_print_buf.str, "second") && !strstr(fg.graph_print_buf.str, "first"));
    print_graphs_file = dash;
    av_assert0(!print_filtergraphs(graphs, 1, NULL, 0, NULL, 0));
    avfilter_graph_free(&filters);

    print_graphs = 1;
    print_graphs_format = unknown;
    av_assert0(print_filtergraphs(NULL, 0, NULL, 0, NULL, 0) == AVERROR(EINVAL));
    print_graphs_format = json;
    av_max_alloc(1);
    av_assert0(print_filtergraphs(NULL, 0, NULL, 0, NULL, 0) == AVERROR(EINVAL));
    av_max_alloc(INT_MAX);

    print_graphs_file = missing;
    av_assert0(print_filtergraphs(NULL, 0, NULL, 0, NULL, 0) == AVERROR(ENOENT));
    av_assert0(log_reports == 0);
    print_graphs_file = devnull;
    close_error = AVERROR(ENOSPC);
    av_assert0(print_filtergraphs(NULL, 0, NULL, 0, NULL, 0) == AVERROR(ENOSPC));
    av_assert0(log_reports == 1);
    printf("errors %d reports %d\n", warnings, log_reports);
    return 0;
}
