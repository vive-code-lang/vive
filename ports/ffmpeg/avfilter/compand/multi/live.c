/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/intfloat.h"
#include "libavutil/opt.h"

static int observe(int mode, const char *configuration)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src = NULL, *dsp = NULL, *sink = NULL;
    AVFrame *input = NULL, *output = av_frame_alloc();
    AVBufferRef *witness = NULL;
    uint8_t *visible = NULL;
    const int sizes[] = {3, 9, 1, 13, 5};
    int status = 1;
    if (!graph || !output || fesetround(mode))
        goto done;
    graph->nb_threads = 1;
    if (avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "src",
                                     "sample_fmt=dblp:sample_rate=8000:channel_layout=stereo:time_base=1/8000", NULL, graph) < 0 ||
        avfilter_graph_create_filter(&dsp, avfilter_get_by_name("mcompand"), "multi", configuration, NULL, graph) < 0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, graph) < 0 ||
        avfilter_link(src,0,dsp,0) < 0 || avfilter_link(dsp,0,sink,0) < 0 || avfilter_graph_config(graph,NULL) < 0 ||
        av_opt_get(dsp, "args", AV_OPT_SEARCH_CHILDREN, &visible) < 0)
        goto done;
    printf("args %s\n",visible);
    for (unsigned n = 0; n < sizeof(sizes)/sizeof(*sizes); n++) {
        input = av_frame_alloc();
        if (!input)
            goto done;
        input->format = AV_SAMPLE_FMT_DBLP;
        input->sample_rate = 8000;
        input->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_STEREO;
        input->nb_samples = sizes[n];
        input->pts = 113 + 17*n;
        if (av_frame_get_buffer(input, 0) < 0 || av_dict_set(&input->metadata, "tag", "present", 0) < 0)
            goto done;
        for (int ch = 0; ch < 2; ch++)
            for (int i = 0; i < input->nb_samples; i++)
                ((double *)input->extended_data[ch])[i] = (int)((i*17 + ch*71 + n*83) % 99 - 49)/64.;
        witness = av_buffer_ref(input->buf[0]);
        if (!witness || av_buffersrc_add_frame(src,input) < 0 || av_buffersink_get_frame(sink,output) < 0)
            goto done;
        if (output->pts != 113 + 17*n || output->nb_samples != sizes[n] || output->format != AV_SAMPLE_FMT_DBLP ||
            output->extended_data[0] == witness->data || av_buffer_get_ref_count(witness) != 1 ||
            av_dict_get(output->metadata, "tag", NULL, 0))
            goto done;
        printf("frame %"PRId64" %d\n", output->pts, output->nb_samples);
        for (int ch = 0; ch < 2; ch++)
            for (int i = 0; i < output->nb_samples; i++)
                printf("%016"PRIx64"\n", av_double2int(((double *)output->extended_data[ch])[i]));
        av_buffer_unref(&witness);
        av_frame_free(&input);
        av_frame_unref(output);
    }
    if (av_buffersrc_add_frame(src,NULL) < 0 || av_buffersink_get_frame(sink,output) != AVERROR_EOF)
        goto done;
    status = 0;
done:
    av_free(visible);
    av_buffer_unref(&witness);
    av_frame_free(&input);
    av_frame_free(&output);
    avfilter_graph_free(&graph);
    return status;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    const char *options[] = {
        "0.002,0.019 2 -60/-54,-18/-30,0/-4 0",
        "0.001,0.01 4 -70/-56,-31/-24,0/-9 411 .00075 -3|0,0 2 -60/-48,-11/-16,0/-1 0 .00025 -6"
    };
    av_log_set_level(AV_LOG_ERROR);
    for (unsigned i = 0; i < sizeof(modes)/sizeof(*modes); i++)
        for (unsigned j = 0; j < sizeof(options)/sizeof(*options); j++)
            if (observe(modes[i],options[j]))
                return 1;
    return 0;
}
