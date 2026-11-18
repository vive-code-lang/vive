/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveGraphImage {
    AVFrame *frame;
    ptrdiff_t pitch[4];
    size_t size[4];
} ViveGraphImage;
typedef struct ViveGraphFrame { SwsPass *pass; AVFrame *frame; } ViveGraphFrame;
typedef struct ViveGraphAdd {
    SwsGraph *graph;
    enum AVPixelFormat format;
    int width, height;
    SwsPass *input, *pass;
    void *priv;
    sws_filter_run_t run;
} ViveGraphAdd;
static int frame_alloc_planes(AVFrame *dst);
static int pass_alloc_output(SwsPass *pass);
static void free_buffer(AVRefStructOpaque, void *);

bool ff_vive_sws_graph_check_size(uint64_t state, uint64_t *rc)
{
    const AVFrame *f = ((const ViveGraphImage *)(uintptr_t)state)->frame;
    *rc = (int64_t)av_image_check_size2(f->width, f->height, INT64_MAX, f->format, 0, NULL);
    return true;
}

bool ff_vive_sws_graph_image_strides(uint64_t state, uint64_t width, uint64_t *rc)
{
    AVFrame *f = ((const ViveGraphImage *)(uintptr_t)state)->frame;
    *rc = (int64_t)av_image_fill_linesizes(f->linesize, f->format, width);
    return true;
}

bool ff_vive_sws_graph_image_pitch(uint64_t state, uint64_t i, uint64_t *pitch)
{
    *pitch = ((const ViveGraphImage *)(uintptr_t)state)->frame->linesize[i];
    return true;
}

bool ff_vive_sws_graph_set_image_pitch(uint64_t state, uint64_t i, uint64_t pitch)
{
    ViveGraphImage *s = (void *)(uintptr_t)state;
    s->pitch[i] = s->frame->linesize[i] = pitch;
    return true;
}

bool ff_vive_sws_graph_plane_sizes(uint64_t state, uint64_t *rc)
{
    ViveGraphImage *s = (void *)(uintptr_t)state;
    *rc = (int64_t)av_image_fill_plane_sizes(s->size, s->frame->format, s->frame->height, s->pitch);
    return true;
}

bool ff_vive_sws_graph_plane_size(uint64_t state, uint64_t i, uint64_t *size)
{
    *size = ((const ViveGraphImage *)(uintptr_t)state)->size[i];
    return true;
}

bool ff_vive_sws_graph_allocate_plane(uint64_t state, uint64_t i, uint64_t size, uint64_t *got)
{
    AVFrame *f = ((const ViveGraphImage *)(uintptr_t)state)->frame;
    AVBufferRef *b = av_buffer_alloc(size);
    if (b) { f->data[i] = b->data; f->buf[i] = b; }
    *got = b != NULL;
    return true;
}

bool ff_vive_sws_graph_new_frame(uint64_t state, uint64_t *got)
{
    ViveGraphFrame *s = (void *)(uintptr_t)state;
    AVFrame *f = s->frame = av_frame_alloc();
    if (f) { f->format = s->pass->format; f->width = s->pass->output->width; f->height = s->pass->output->height; }
    *got = f != NULL;
    return true;
}

bool ff_vive_sws_graph_fill_frame(uint64_t state, uint64_t *rc)
{
    *rc = (int64_t)frame_alloc_planes(((const ViveGraphFrame *)(uintptr_t)state)->frame);
    return true;
}

bool ff_vive_sws_graph_free_frame(uint64_t state)
{
    av_frame_free(&((ViveGraphFrame *)(uintptr_t)state)->frame);
    return true;
}

bool ff_vive_sws_graph_bind_frame(uint64_t state)
{
    ViveGraphFrame *s = (void *)(uintptr_t)state;
    s->pass->output->avframe = s->frame;
    ff_sws_frame_from_avframe(&s->pass->output->frame, s->frame);
    return true;
}

bool ff_vive_sws_graph_create_pass(uint64_t state, uint64_t *got)
{
    ViveGraphAdd *s = (void *)(uintptr_t)state;
    SwsPass *p = s->pass = av_mallocz(sizeof(*p));
    if (p) { p->graph = s->graph; p->run = s->run; p->priv = s->priv; p->format = s->format;
             p->width = s->width; p->height = s->height; p->input = s->input; }
    *got = p != NULL;
    return true;
}

bool ff_vive_sws_graph_create_buffer(uint64_t state, uint64_t *got)
{
    SwsPass *p = ((ViveGraphAdd *)(uintptr_t)state)->pass;
    p->output = av_refstruct_alloc_ext(sizeof(*p->output), 0, NULL, free_buffer);
    *got = p->output != NULL;
    return true;
}

bool ff_vive_sws_graph_fill_input(uint64_t state, uint64_t *rc)
{
    *rc = (int64_t)pass_alloc_output(((const ViveGraphAdd *)(uintptr_t)state)->input);
    return true;
}

bool ff_vive_sws_graph_shape_pass(uint64_t state, uint64_t grain, uint64_t count, uint64_t padded)
{
    SwsPass *p = ((ViveGraphAdd *)(uintptr_t)state)->pass;
    p->slice_h = grain; p->num_slices = count;
    p->output->width = p->width; p->output->height = padded;
    return true;
}

bool ff_vive_sws_graph_store_pass(uint64_t state, uint64_t *rc)
{
    ViveGraphAdd *s = (void *)(uintptr_t)state;
    *rc = (int64_t)av_dynarray_add_nofree(&s->graph->passes, &s->graph->num_passes, s->pass);
    return true;
}

bool ff_vive_sws_graph_drop_pass(uint64_t state)
{
    SwsPass *p = ((ViveGraphAdd *)(uintptr_t)state)->pass;
    av_refstruct_unref(&p->output); av_free(p);
    return true;
}
