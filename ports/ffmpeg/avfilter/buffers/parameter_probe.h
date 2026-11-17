/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "libavutil/hwcontext.h"

static Graph parameter_graph(int audio)
{
    Graph g = { .graph = avfilter_graph_alloc() };
    AVBufferSrcParameters *p = av_buffersrc_parameters_alloc();
    CHECK(g.graph && p);
    g.graph->nb_threads = 1;
    g.src = avfilter_graph_alloc_filter(g.graph, avfilter_get_by_name(audio ? "abuffer" : "buffer"), "source");
    CHECK(g.src);
    if (audio) {
        p->format = AV_SAMPLE_FMT_S16P;
        p->sample_rate = 48000;
        av_channel_layout_default(&p->ch_layout, 2);
        p->time_base = (AVRational){ 1, 48000 };
    } else {
        p->format = AV_PIX_FMT_GRAY8;
        p->width = 3;
        p->height = 2;
        p->time_base = (AVRational){ 1, 25 };
    }
    CHECK(av_buffersrc_parameters_set(g.src, p) == 0);
    av_channel_layout_uninit(&p->ch_layout);
    av_free(p);
    CHECK(avfilter_init_str(g.src, NULL) == 0);
    CHECK(avfilter_graph_create_filter(&g.sink, avfilter_get_by_name(audio ? "abuffersink" : "buffersink"),
                                       "sink", NULL, NULL, g.graph) == 0);
    CHECK(avfilter_link(g.src, 0, g.sink, 0) == 0);
    return g;
}

static AVFrameSideData *side(AVFrame *f, enum AVFrameSideDataType type, int id, int *released)
{
    uint8_t *data = av_malloc(36);
    AVBufferRef *ref;
    AVFrameSideData *sd;
    CHECK(data);
    memset(data, id, 36);
    ref = av_buffer_create(data, 36, count_free, released, 0);
    CHECK(ref);
    sd = av_frame_new_side_data_from_buf(f, type, ref);
    CHECK(sd && av_dict_set(&sd->metadata, "state", "initial", 0) == 0);
    return sd;
}

static void params_side(int audio)
{
    Graph g = parameter_graph(audio);
    AVFrame *f = av_frame_alloc();
    AVBufferSrcParameters *p = av_buffersrc_parameters_alloc();
    AVFrameSideData *inputs[2];
    const AVFrameSideData *const *output;
    int count, released[3] = { 0 };
    CHECK(f && p);
    AVFrameSideData *old = side(f, AV_FRAME_DATA_DISPLAYMATRIX, 17, &released[0]);
    inputs[0] = old;
    p->side_data = inputs;
    p->nb_side_data = 1;
    CHECK(av_buffersrc_parameters_set(g.src, p) == 0 && av_buffer_get_ref_count(old->buf) == 2);
    p->nb_side_data = 0;
    CHECK(av_buffersrc_parameters_set(g.src, p) == 0 && av_buffer_get_ref_count(old->buf) == 2);
    inputs[0] = side(f, AV_FRAME_DATA_SEI_UNREGISTERED, 31, &released[1]);
    inputs[1] = side(f, AV_FRAME_DATA_SEI_UNREGISTERED, 47, &released[2]);
    p->nb_side_data = 2;
    CHECK(av_buffersrc_parameters_set(g.src, p) == 0 && av_buffer_get_ref_count(old->buf) == 1);
    CHECK(av_dict_set(&inputs[0]->metadata, "state", "changed", 0) == 0);
    CHECK(avfilter_graph_config(g.graph, NULL) == 0);
    output = av_buffersink_get_side_data(g.sink, &count);
    CHECK(count == 2 && output);
    for (int i = 0; i < count; ++i) {
        const AVDictionaryEntry *tag = av_dict_get(output[i]->metadata, "state", NULL, 0);
        CHECK(output[i] != inputs[i] && output[i]->data == inputs[i]->data);
        CHECK(tag && !strcmp(tag->value, "initial") && av_buffer_get_ref_count(inputs[i]->buf) == 3);
    }
    av_frame_free(&f);
    CHECK(released[0] == 1 && !released[1] && !released[2]);
    CHECK(output[0]->data[0] == 31 && output[1]->data[0] == 47);
    avfilter_graph_free(&g.graph);
    CHECK(released[1] == 1 && released[2] == 1);
    av_free(p);
    puts(audio ? "audio parameters: ordered referenced side data and cloned metadata" :
                 "video parameters: ordered referenced side data and cloned metadata");
}

static void params_refusal(void)
{
    Graph g = parameter_graph(0);
    AVFrame *f = av_frame_alloc();
    AVBufferSrcParameters *p = av_buffersrc_parameters_alloc();
    AVFrameSideData *items[2];
    int count, released[2] = { 0 };
    CHECK(f && p);
    AVFrameSideData *old = side(f, AV_FRAME_DATA_SEI_UNREGISTERED, 71, &released[0]);
    AVFrameSideData *first = side(f, AV_FRAME_DATA_DISPLAYMATRIX, 89, &released[1]);
    p->side_data = items;
    for (int failure = 0; failure < 3; ++failure) {
        int ret;
        p->nb_side_data = 1;
        items[0] = old;
        CHECK(av_buffersrc_parameters_set(g.src, p) == 0 && av_buffer_get_ref_count(old->buf) == 2);
        items[0] = first;
        items[1] = failure == 1 ? NULL : first;
        p->nb_side_data = 2;
        if (failure == 2)
            av_max_alloc(1);
        ret = av_buffersrc_parameters_set(g.src, p);
        av_max_alloc(INT_MAX);
        CHECK(ret == AVERROR(failure == 0 ? EEXIST : failure == 1 ? EINVAL : ENOMEM));
        CHECK(av_buffer_get_ref_count(old->buf) == 1 && av_buffer_get_ref_count(first->buf) == 1);
    }
    CHECK(avfilter_graph_config(g.graph, NULL) == 0);
    CHECK(!av_buffersink_get_side_data(g.sink, &count) && count == 0);
    avfilter_graph_free(&g.graph);
    av_frame_free(&f);
    CHECK(released[0] == 1 && released[1] == 1);
    av_free(p);
    puts("parameter refusal: EEXIST/EINVAL/ENOMEM clear old and partial side data, caller keeps both refs");
}

static void params_hw(void)
{
    Graph g = parameter_graph(0);
    AVBufferSrcParameters *p = av_buffersrc_parameters_alloc();
    int released[2] = { 0 };
    AVBufferRef *refs[2];
    AVFrame *f = av_frame_alloc();
    int side_released[2] = { 0 };
    CHECK(p && f);
    /* Test the reference holder before device negotiation. */
    for (int i = 0; i < 2; ++i) {
        uint8_t *held = av_mallocz(sizeof(AVHWFramesContext));
        CHECK(held);
        refs[i] = av_buffer_create(held, sizeof(AVHWFramesContext), count_free, &released[i], 0);
        CHECK(refs[i]);
    }
    p->hw_frames_ctx = refs[0];
    CHECK(av_buffersrc_parameters_set(g.src, p) == 0 && av_buffer_get_ref_count(refs[0]) == 2);
    p->hw_frames_ctx = NULL;
    CHECK(av_buffersrc_parameters_set(g.src, p) == 0 && av_buffer_get_ref_count(refs[0]) == 2);
    p->hw_frames_ctx = refs[1];
    CHECK(av_buffersrc_parameters_set(g.src, p) == 0);
    CHECK(av_buffer_get_ref_count(refs[0]) == 1 && av_buffer_get_ref_count(refs[1]) == 2);
    AVFrameSideData *old = side(f, AV_FRAME_DATA_DISPLAYMATRIX, 19, &side_released[0]);
    AVFrameSideData *next = side(f, AV_FRAME_DATA_SEI_UNREGISTERED, 23, &side_released[1]);
    p->hw_frames_ctx = NULL;
    p->side_data = &old;
    p->nb_side_data = 1;
    CHECK(av_buffersrc_parameters_set(g.src, p) == 0 && av_buffer_get_ref_count(old->buf) == 2);
    p->side_data = &next;
    p->hw_frames_ctx = refs[0];
    av_max_alloc(1);
    int ret = av_buffersrc_parameters_set(g.src, p);
    av_max_alloc(INT_MAX);
    CHECK(ret == AVERROR(ENOMEM) && av_buffer_get_ref_count(refs[0]) == 1 && av_buffer_get_ref_count(refs[1]) == 1);
    CHECK(av_buffer_get_ref_count(old->buf) == 2 && av_buffer_get_ref_count(next->buf) == 1);
    CHECK(av_buffersrc_parameters_set(g.src, p) == 0);
    CHECK(av_buffer_get_ref_count(old->buf) == 1 && av_buffer_get_ref_count(next->buf) == 2);
    av_buffer_unref(&refs[0]);
    av_buffer_unref(&refs[1]);
    av_frame_free(&f);
    CHECK(released[0] == 0 && released[1] == 1);
    avfilter_graph_free(&g.graph);
    CHECK(released[0] == 1 && side_released[0] == 1 && side_released[1] == 1);
    av_free(p);
    puts("hardware parameter holder: replacement, absence, ENOMEM and destruction preserve refcounts");
}
