/* SPDX-License-Identifier: LGPL-2.1-or-later */
#if CONFIG_LIBVIVE_SWSCALE_GRAPH_VULKAN && CONFIG_VULKAN && CONFIG_UNSTABLE
#include <vk_graph_copy.h>
#endif
typedef struct ViveGraphConstruction {
    SwsGraph *graph;
    SwsFormat src, dst;
    SwsPass *pass;
    SwsColorMap map;
    SwsLut3D *lut;
    enum AVPixelFormat in, out;
} ViveGraphConstruction;

bool ff_vive_sws_graph_color_info(uint64_t state, uint64_t *gray_in, uint64_t *gray_out, uint64_t *hw)
{
    const ViveGraphConstruction *s = (const void *)(uintptr_t)state;
    *gray_in = isGray(s->src.format); *gray_out = isGray(s->dst.format);
    *hw = s->src.hw_format != AV_PIX_FMT_NONE || s->dst.hw_format != AV_PIX_FMT_NONE;
    return true;
}

bool ff_vive_sws_graph_infer_map(uint64_t state, uint64_t source, uint64_t *noop)
{
    ViveGraphConstruction *s = (void *)(uintptr_t)state;
    if (source == 1) s->dst.color = s->src.color;
    if (source == 2) s->src.color = s->dst.color;
    s->graph->incomplete |= ff_infer_colors(&s->src.color, &s->dst.color);
    s->map = (SwsColorMap){.intent=s->graph->ctx->intent, .src=s->src.color, .dst=s->dst.color};
    *noop = ff_sws_color_map_noop(&s->map);
    return true;
}

bool ff_vive_sws_graph_new_lut(uint64_t state, uint64_t *got)
{
    ViveGraphConstruction *s = (void *)(uintptr_t)state;
    *got = (s->lut = ff_sws_lut3d_alloc()) != NULL;
    return true;
}

bool ff_vive_sws_graph_lut_formats(uint64_t state, uint64_t *convert)
{
    ViveGraphConstruction *s = (void *)(uintptr_t)state;
    s->in = ff_sws_lut3d_pick_pixfmt(s->src, 0);
    s->out = ff_sws_lut3d_pick_pixfmt(s->dst, 1);
    *convert = s->src.format != s->in;
    return true;
}

bool ff_vive_sws_graph_input_format(uint64_t state, uint64_t *rc)
{
    ViveGraphConstruction *s = (void *)(uintptr_t)state;
    SwsFormat tmp = s->src;
    tmp.format = s->in;
    *rc = (int64_t)add_convert_pass(s->graph, &s->src, &tmp, s->pass, &s->pass);
    return true;
}

bool ff_vive_sws_graph_generate_lut(uint64_t state, uint64_t *rc)
{
    ViveGraphConstruction *s = (void *)(uintptr_t)state;
    *rc = (int64_t)ff_sws_lut3d_generate(s->lut, s->in, s->out, &s->map);
    return true;
}

bool ff_vive_sws_graph_append_lut(uint64_t state, uint64_t *rc)
{
    ViveGraphConstruction *s = (void *)(uintptr_t)state;
    int ret = ff_sws_graph_add_pass(s->graph, s->out, s->src.width, s->src.height,
                                    s->pass, 1, s->lut, run_lut3d, &s->pass);
    if (!ret) { s->pass->setup = setup_lut3d; s->pass->free = free_lut3d; }
    *rc = (int64_t)ret;
    return true;
}

bool ff_vive_sws_graph_free_lut(uint64_t state)
{
    ViveGraphConstruction *s = (void *)(uintptr_t)state;
    ff_sws_lut3d_free(&s->lut);
    return true;
}

bool ff_vive_sws_graph_finish_format(uint64_t state, uint64_t *same)
{
    ViveGraphConstruction *s = (void *)(uintptr_t)state;
    s->src = s->graph->src; s->dst = s->graph->dst;
    if (s->pass) s->src.format = s->pass->format;
    s->src.color = s->dst.color;
    *same = ff_fmt_equal(&s->src, &s->dst);
    return true;
}

bool ff_vive_sws_graph_output_format(uint64_t state, uint64_t *rc)
{
    ViveGraphConstruction *s = (void *)(uintptr_t)state;
    *rc = (int64_t)add_convert_pass(s->graph, &s->src, &s->dst, s->pass, &s->pass);
    return true;
}

bool ff_vive_sws_graph_have_pass(uint64_t state, uint64_t *pass)
{
    const ViveGraphConstruction *s = (const void *)(uintptr_t)state;
    *pass = s->pass != NULL;
    return true;
}

bool ff_vive_sws_graph_append_copy(uint64_t state, uint64_t *rc)
{
    ViveGraphConstruction *s = (void *)(uintptr_t)state;
    s->graph->noop = 1;
#if CONFIG_LIBVIVE_SWSCALE_GRAPH_VULKAN && CONFIG_VULKAN && CONFIG_UNSTABLE
    if (s->dst.hw_format == AV_PIX_FMT_VULKAN) {
        *rc = (int64_t)ff_vive_sws_vk_copy_pass(s->graph, &s->dst, NULL, s->pass, &s->pass);
        return true;
    }
#endif
    *rc = (int64_t)ff_sws_graph_add_pass(s->graph, s->dst.format, s->dst.width, s->dst.height,
                                          NULL, 1, NULL, run_copy, &s->pass);
    return true;
}
