/* SPDX-License-Identifier: LGPL-2.1-or-later */
static AVFilterContext *config_ctx(uint64_t link)
{
    return ((AVFilterLink *)(uintptr_t)link)->src;
}

static V360Context *config_state(uint64_t link)
{
    return config_ctx(link)->priv;
}

bool ff_v360_initialize(uint64_t link, uint64_t depth, uint64_t bytes, uint64_t maximum, uint64_t elements)
{
    V360Context *s = config_state(link);
    s->mask_size = bytes;
    s->max_value = maximum;
    s->elements = elements;
    s->remap_slice = checked_remap;
    ff_v360_init(s, depth);
    return true;
}

bool ff_v360_rotation_order(uint64_t link)
{
    V360Context *s = config_state(link);
    uint64_t diagnostic, c;
    if (!vive_v360_order((const uint8_t *)s->rorder, strlen(s->rorder),
                          (uint8_t *)s->rotation_order, sizeof(s->rotation_order),
                          HAVE_BIGENDIAN, &diagnostic, &c))
        return false;
    if (diagnostic == 1)
        av_log(config_ctx(link), AV_LOG_WARNING, "Incomplete rorder option. Direction for all 3 rotation orders should be specified. Switching to default rorder.\n");
    if (diagnostic == 2)
        av_log(config_ctx(link), AV_LOG_WARNING, "Incorrect rotation order symbol '%c' in rorder option. Switching to default rorder.\n", (int)c);
    return true;
}

bool ff_v360_input_dimensions(uint64_t link, uint64_t w, uint64_t h)
{
    V360Context *s = config_state(link);
    s->in_width = w;
    s->in_height = h;
    return true;
}

bool ff_v360_output_dimensions(uint64_t link, uint64_t w, uint64_t h)
{
    V360Context *s = config_state(link);
    s->width = w;
    s->height = h;
    return true;
}

bool ff_v360_geometry(uint64_t link, uint64_t tag, uint64_t w, uint64_t h, uint64_t cw, uint64_t ch)
{
    V360Context *s = config_state(link);
    int *widths[] = { s->inplanewidth, s->in_offset_w, s->pr_width, s->out_offset_w, s->planewidth };
    int *heights[] = { s->inplaneheight, s->in_offset_h, s->pr_height, s->out_offset_h, s->planeheight };
    widths[tag][0] = widths[tag][3] = w;
    widths[tag][1] = widths[tag][2] = cw;
    heights[tag][0] = heights[tag][3] = h;
    heights[tag][1] = heights[tag][2] = ch;
    return true;
}

bool ff_v360_read_fov(uint64_t link, uint64_t input, uint64_t *x, uint64_t *y, uint64_t *d)
{
    V360Context *s = config_state(link);
    *x = av_float2int(input ? s->ih_fov : s->h_fov);
    *y = av_float2int(input ? s->iv_fov : s->v_fov);
    *d = av_float2int(input ? s->id_fov : s->d_fov);
    return true;
}

bool ff_v360_apply_fov(uint64_t link, uint64_t input, uint64_t x, uint64_t y, uint64_t rx, uint64_t ry)
{
    V360Context *s = config_state(link);
    float *range = input ? s->iflat_range : s->flat_range;
    if (input) {
        s->ih_fov = av_int2float(x);
        s->iv_fov = av_int2float(y);
    } else {
        s->h_fov = av_int2float(x);
        s->v_fov = av_int2float(y);
    }
    range[0] = av_int2float(rx);
    range[1] = av_int2float(ry);
    return true;
}

bool ff_v360_install_projection(uint64_t link, uint64_t input, uint64_t family)
{
    V360Context *s = config_state(link);
    if (input)
        s->in_transform = family == 1 ? checked_cube_unproject : family == 2 ? checked_atlas_unproject : checked_unproject;
    else
        s->out_transform = family == 1 ? checked_cube_project : family == 2 ? checked_atlas_project : checked_project;
    return true;
}

bool ff_v360_prepare_cube(uint64_t link, uint64_t input, uint64_t eac, uint64_t *rc)
{
    V360Context *s = config_state(link);
    char *faces = input ? s->in_forder : s->out_forder;
    char *rotations = input ? s->in_frot : s->out_frot;
    int *order = input ? s->in_cubemap_face_order : s->out_cubemap_direction_order;
    int *turns = input ? s->in_cubemap_face_rotation : s->out_cubemap_face_rotation;
    uint64_t diagnostic, c;
    size_t span = NB_FACES * sizeof(*order);
    if (!vive_v360_cube_options((uint8_t *)faces, strlen(faces), (uint8_t *)rotations, strlen(rotations),
                                (uint8_t *)order, span, (uint8_t *)turns, span, eac, input,
                                HAVE_BIGENDIAN, &diagnostic, &c))
        return false;
    const char *io = input ? "in" : "out";
    switch (diagnostic) {
    case 1: av_log(config_ctx(link), AV_LOG_ERROR, "Incomplete %s_forder option. Direction for all 6 faces should be specified.\n", io); break;
    case 2: av_log(config_ctx(link), AV_LOG_ERROR, "Incorrect direction symbol '%c' in %s_forder option.\n", (int)c, io); break;
    case 3: av_log(config_ctx(link), AV_LOG_ERROR, "Incomplete %s_frot option. Rotation for all 6 faces should be specified.\n", io); break;
    case 4: av_log(config_ctx(link), AV_LOG_ERROR, "Incorrect rotation symbol '%c' in %s_frot option.\n", (int)c, io); break;
    }
    *rc = diagnostic ? AVERROR(EINVAL) : 0;
    return true;
}

bool ff_v360_config_diagnostic(uint64_t link, uint64_t kind)
{
    av_log(config_ctx(link), AV_LOG_ERROR, "%s\n", kind ? "Both width and height values should be specified."
                                                        : "Supplied format is not accepted as input.");
    return true;
}

bool ff_v360_frame_layout(uint64_t link, uint64_t w, uint64_t h, uint64_t workers,
                          uint64_t planes, uint64_t tables, uint64_t stride, uint64_t cstride)
{
    AVFilterLink *out = (AVFilterLink *)(uintptr_t)link;
    V360Context *s = out->src->priv;
    out->w = w;
    out->h = h;
    s->nb_threads = workers;
    s->nb_planes = planes;
    s->nb_allocated = tables;
    s->map[0] = s->map[3] = 0;
    s->map[1] = s->map[2] = tables - 1;
    s->uv_linesize[0] = s->uv_linesize[3] = stride;
    s->uv_linesize[1] = s->uv_linesize[2] = cstride;
    return true;
}

bool ff_v360_reserve_workers(uint64_t link, uint64_t workers, uint64_t *ok)
{
    V360Context *s = config_state(link);
    if (!s->slice_remap)
        s->slice_remap = av_calloc(workers, sizeof(*s->slice_remap));
    *ok = s->slice_remap != NULL;
    return true;
}

bool ff_v360_reserve_plane(uint64_t link, uint64_t worker, uint64_t plane, uint64_t field,
                           uint64_t count, uint64_t width, uint64_t *ok)
{
    SliceXYRemap *r = &config_state(link)->slice_remap[worker];
    if (field == 3) {
        if (!r->mask)
            r->mask = av_calloc(count, width);
        *ok = r->mask != NULL;
    } else {
        int16_t **slot = field == 0 ? &r->u[plane] : field == 1 ? &r->v[plane] : &r->ker[plane];
        if (!*slot)
            *slot = av_calloc(count, width);
        *ok = *slot != NULL;
    }
    return true;
}

bool ff_v360_apply_rotation(uint64_t link)
{
    V360Context *s = config_state(link);
    checked_rotation(s->yaw, s->pitch, s->roll, s->rot_quaternion, s->rotation_order);
    return true;
}

bool ff_v360_build_maps(uint64_t link, uint64_t h, uint64_t v, uint64_t d)
{
    V360Context *s = config_state(link);
    s->output_mirror_modifier[0] = av_int2float(h);
    s->output_mirror_modifier[1] = av_int2float(v);
    s->output_mirror_modifier[2] = av_int2float(d);
    ff_filter_execute(config_ctx(link), checked_build_map, NULL, NULL, s->nb_threads);
    return true;
}

static int config_output(AVFilterLink *outlink)
{
    AVFilterContext *ctx = outlink->src;
    AVFilterLink *in = ctx->inputs[0];
    V360Context *s = ctx->priv;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(in->format);
    uint64_t rc;
    int flips = s->h_flip | (s->v_flip << 1) | (s->d_flip << 2);
    if (!vive_v360_config((uintptr_t)outlink, s->in, s->out, s->interp,
                          s->in_stereo, s->out_stereo, s->in_transpose, s->out_transpose,
                          in->w, in->h, s->width, s->height, desc->log2_chroma_w, desc->log2_chroma_h,
                          desc->comp[0].depth, av_pix_fmt_count_planes(in->format),
                          !!(desc->flags & AV_PIX_FMT_FLAG_ALPHA), s->alpha, ff_filter_get_nb_threads(ctx),
                          flips, AVERROR(EINVAL), AVERROR(ENOMEM), &rc))
        return AVERROR_BUG;
    return (int)rc;
}
