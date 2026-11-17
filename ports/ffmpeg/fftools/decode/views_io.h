/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked decoder. */

bool vdec_views_manual(uint64_t dp, uint64_t *active)
{
    *active = ((DecoderPriv *)(uintptr_t)dp)->multiview_user_config;
    return true;
}

bool vdec_views_input_spec(uint64_t spec, uint64_t *kind, uint64_t *value)
{
    const ViewSpecifier *vs = (const ViewSpecifier *)(uintptr_t)spec;
    *kind = vs ? vs->type : VIEW_SPECIFIER_TYPE_NONE;
    *value = vs && vs->type != VIEW_SPECIFIER_TYPE_NONE && vs->type != VIEW_SPECIFIER_TYPE_ALL ? vs->val : 0;
    return true;
}

bool vdec_views_requests(uint64_t dp, uint64_t *n)
{
    *n = ((DecoderPriv *)(uintptr_t)dp)->nb_views_requested;
    return true;
}

bool vdec_views_request_at(uint64_t dp, uint64_t i, uint64_t *kind, uint64_t *value, uint64_t *out)
{
    DecoderPriv *d = (DecoderPriv *)(uintptr_t)dp;
    *kind = d->views_requested[i].vs.type;
    *value = *kind == VIEW_SPECIFIER_TYPE_ALL ? 0 : d->views_requested[i].vs.val;
    *out = d->views_requested[i].out_idx;
    return true;
}

bool vdec_views_write_source(uint64_t dp, uint64_t src, uint64_t out)
{
    DecoderPriv *d = (DecoderPriv *)(uintptr_t)dp;
    *(SchedulerNode *)(uintptr_t)src = SCH_DEC_OUT(d->sch_idx, (unsigned)out);
    return true;
}

bool vdec_views_grow_requests(uint64_t dp, uint64_t *code)
{
    DecoderPriv *d = (DecoderPriv *)(uintptr_t)dp;
    *code = GROW_ARRAY(d->views_requested, d->nb_views_requested);
    return true;
}

bool vdec_views_next_output(uint64_t dp, uint64_t *code)
{
    DecoderPriv *d = (DecoderPriv *)(uintptr_t)dp;
    *code = sch_add_dec_output(d->sch, d->sch_idx);
    return true;
}

bool vdec_views_record(uint64_t dp, uint64_t i, uint64_t kind, uint64_t value, uint64_t spec, uint64_t out)
{
    DecoderPriv *d = (DecoderPriv *)(uintptr_t)dp;
    if (kind == VIEW_SPECIFIER_TYPE_ALL)
        memcpy(&d->views_requested[i].vs, (const void *)(uintptr_t)spec, sizeof(ViewSpecifier));
    else
        d->views_requested[i].vs = (ViewSpecifier){ .type = kind, .val = value };
    d->views_requested[i].out_idx = out;
    return true;
}

bool vdec_views_has_opt(uint64_t dict, uint64_t *provided)
{
    *provided = !!av_dict_get((const AVDictionary *)(uintptr_t)dict, "view_ids", NULL, 0);
    return true;
}

bool vdec_views_set_manual(uint64_t dp)
{
    ((DecoderPriv *)(uintptr_t)dp)->multiview_user_config = 1;
    return true;
}

bool vdec_views_error(uint64_t dp, uint64_t event, uint64_t a, uint64_t b)
{
    DecoderPriv *d = (DecoderPriv *)(uintptr_t)dp;
    switch (event) {
    case 0:
        av_log(d, AV_LOG_ERROR, "Manually selecting views with -view_ids cannot be combined "
               "with view selection via stream specifiers. It is strongly recommended you always use stream specifiers only.\n");
        break;
    case 1:
        av_log(d, AV_LOG_ERROR, "Too many view specifiers\n");
        break;
    case 2:
        av_log(d, AV_LOG_WARNING, "Manually selecting views with -view_ids is not recommended, use view specifiers instead\n");
        break;
    case 3:
        av_log(d, AV_LOG_ERROR, "Multiview decoding requested, but decoder '%s' does not support it\n",
               ((const AVCodecContext *)(uintptr_t)a)->codec->name);
        break;
    case 4:
        av_log(d, AV_LOG_ERROR, "Too many views in video: %u\n", (unsigned)a);
        break;
    case 5:
        av_log(d, AV_LOG_ERROR, "No views were selected for decoding\n");
        break;
    case 6:
        av_log(d, AV_LOG_ERROR, "Error setting up multiview decoding: %s\n", av_err2str((int)a));
        break;
    case 7: {
        HWDevice *dev = (HWDevice *)(uintptr_t)a;
        av_log(d, AV_LOG_ERROR, "Invalid hwaccel device specified for decoder: device %s of type %s is not usable with hwaccel %s.\n",
               dev->name, av_hwdevice_get_type_name(dev->type), av_hwdevice_get_type_name(b));
        break;
    }
    case 8:
        av_log(d, AV_LOG_INFO, "Using auto hwaccel type %s with existing device %s.\n",
               av_hwdevice_get_type_name(a), ((HWDevice *)(uintptr_t)b)->name);
        break;
    case 9:
        av_log(d, AV_LOG_INFO, "Using auto hwaccel type %s with new device created from %s.\n",
               av_hwdevice_get_type_name(a), (const char *)(uintptr_t)b);
        break;
    case 10:
        av_log(d, AV_LOG_INFO, "Using auto hwaccel type %s with new default device.\n", av_hwdevice_get_type_name(a));
        break;
    case 11:
        av_log(d, AV_LOG_INFO, "Auto hwaccel disabled: no device found.\n");
        break;
    default:
        av_log(d, AV_LOG_ERROR, "No device available for decoder: device type %s needed for codec %s.\n",
               av_hwdevice_get_type_name(a), ((const AVCodec *)(uintptr_t)b)->name);
    }
    return true;
}

bool vdec_views_reset_map(uint64_t dp)
{
    DecoderPriv *d = (DecoderPriv *)(uintptr_t)dp;
    av_freep(&d->view_map);
    d->nb_view_map = 0;
    return true;
}

bool vdec_views_available(uint64_t ctx, uint64_t positions, uint64_t *code, uint64_t *count)
{
    unsigned n = 0;
    *code = av_opt_get_array_size((AVCodecContext *)(uintptr_t)ctx, positions ? "view_pos_available" : "view_ids_available",
                                  AV_OPT_SEARCH_CHILDREN, &n);
    *count = n;
    return true;
}

bool vdec_views_allocate_unsigned(uint64_t count, uint64_t *ptr)
{
    *ptr = (uintptr_t)av_calloc(count, sizeof(unsigned));
    return true;
}

bool vdec_views_allocate_ids(uint64_t count, uint64_t *ptr)
{
    *ptr = (uintptr_t)av_malloc_array(count, sizeof(int));
    return true;
}

bool vdec_views_read_array(uint64_t ctx, uint64_t positions, uint64_t count, uint64_t dest, uint64_t *code)
{
    *code = av_opt_get_array((AVCodecContext *)(uintptr_t)ctx, positions ? "view_pos_available" : "view_ids_available",
                             AV_OPT_SEARCH_CHILDREN, 0, count, AV_OPT_TYPE_UINT, (unsigned *)(uintptr_t)dest);
    return true;
}

bool vdec_views_unsigned_at(uint64_t array, uint64_t i, uint64_t *value)
{
    *value = ((unsigned *)(uintptr_t)array)[i];
    return true;
}

bool vdec_views_set_unsigned(uint64_t array, uint64_t i, uint64_t value)
{
    ((unsigned *)(uintptr_t)array)[i] = value;
    return true;
}

bool vdec_views_set_id(uint64_t array, uint64_t i, uint64_t value)
{
    ((int *)(uintptr_t)array)[i] = (int)value;
    return true;
}

bool vdec_views_allocate_map(uint64_t dp, uint64_t n, uint64_t *okay)
{
    DecoderPriv *d = (DecoderPriv *)(uintptr_t)dp;
    d->view_map = av_calloc(n, sizeof(*d->view_map));
    if (d->view_map) d->nb_view_map = n;
    *okay = !!d->view_map;
    return true;
}

bool vdec_views_map_id(uint64_t dp, uint64_t i, uint64_t id)
{
    ((DecoderPriv *)(uintptr_t)dp)->view_map[i].id = id;
    return true;
}

bool vdec_views_route(uint64_t dp, uint64_t i, uint64_t mask)
{
    ((DecoderPriv *)(uintptr_t)dp)->view_map[i].out_mask |= (uintptr_t)mask;
    return true;
}

bool vdec_views_missing_view(uint64_t dp, uint64_t kind, uint64_t value, uint64_t n, uint64_t *fatal)
{
    int level = exit_on_error ? AV_LOG_ERROR : AV_LOG_WARNING;
    DecoderPriv *d = (DecoderPriv *)(uintptr_t)dp;
    switch (kind) {
    case VIEW_SPECIFIER_TYPE_IDX:
        av_log(d, level, "View with index %u requested, but only %u views available "
               "in current video sequence (more views may or may not be available in later sequences).\n",
               (unsigned)value, (unsigned)n);
        break;
    case VIEW_SPECIFIER_TYPE_ID:
        av_log(d, level, "View with ID %u requested, but is not available in the video sequence\n", (unsigned)value);
        break;
    default:
        av_log(d, level, "View position '%s' requested, but is not available in the video sequence\n",
               av_stereo3d_view_name(value));
    }
    *fatal = exit_on_error;
    return true;
}

bool vdec_views_clear_ids(uint64_t ctx)
{
    av_opt_set((AVCodecContext *)(uintptr_t)ctx, "view_ids", NULL, AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool vdec_views_select_ids(uint64_t ctx, uint64_t n, uint64_t ptr, uint64_t *code)
{
    *code = av_opt_set_array((AVCodecContext *)(uintptr_t)ctx, "view_ids", AV_OPT_SEARCH_CHILDREN,
                             0, n, AV_OPT_TYPE_INT, (int *)(uintptr_t)ptr);
    return true;
}

bool vdec_views_temp_frame(uint64_t dp, uint64_t *frame)
{
    *frame = (uintptr_t)((DecoderPriv *)(uintptr_t)dp)->frame_tmp_ref;
    return true;
}

bool vdec_views_new_frame(uint64_t dp, uint64_t *okay)
{
    DecoderPriv *d = (DecoderPriv *)(uintptr_t)dp;
    d->frame_tmp_ref = av_frame_alloc();
    *okay = !!d->frame_tmp_ref;
    return true;
}

bool vdec_views_free_arrays(uint64_t ids, uint64_t pos, uint64_t selected)
{
    av_free((void *)(uintptr_t)ids);
    av_free((void *)(uintptr_t)pos);
    av_free((void *)(uintptr_t)selected);
    return true;
}

bool vdec_views_setup(uint64_t dp, uint64_t ctx, uint64_t *code)
{
    *code = multiview_setup((DecoderPriv *)(uintptr_t)dp, (AVCodecContext *)(uintptr_t)ctx);
    return true;
}

bool vdec_views_pixel(uint64_t list, uint64_t i, uint64_t *format)
{
    *format = (int)((const enum AVPixelFormat *)(uintptr_t)list)[i];
    return true;
}

bool vdec_views_is_hw(uint64_t fmt, uint64_t *active)
{
    *active = !!(av_pix_fmt_desc_get((int)fmt)->flags & AV_PIX_FMT_FLAG_HWACCEL);
    return true;
}

bool vdec_views_hw_settings(uint64_t dp, uint64_t *mode, uint64_t *type)
{
    DecoderPriv *d = (DecoderPriv *)(uintptr_t)dp;
    *mode = d->hwaccel_id;
    *type = d->hwaccel_device_type;
    return true;
}

bool vdec_views_config(uint64_t codec, uint64_t i, uint64_t *ptr)
{
    *ptr = (uintptr_t)avcodec_get_hw_config((const AVCodec *)(uintptr_t)codec, i);
    return true;
}

bool vdec_views_config_fields(uint64_t ptr, uint64_t *device_method, uint64_t *fmt, uint64_t *type)
{
    const AVCodecHWConfig *c = (const AVCodecHWConfig *)(uintptr_t)ptr;
    *device_method = !!(c->methods & AV_CODEC_HW_CONFIG_METHOD_HW_DEVICE_CTX);
    *fmt = (int)c->pix_fmt;
    *type = c->device_type;
    return true;
}

bool vdec_views_select_pixel(uint64_t dp, uint64_t fmt)
{
    ((DecoderPriv *)(uintptr_t)dp)->hwaccel_pix_fmt = (int)fmt;
    return true;
}

bool vdec_views_map_count(uint64_t dp, uint64_t *n)
{
    *n = ((DecoderPriv *)(uintptr_t)dp)->nb_view_map;
    return true;
}

bool vdec_views_frame_id(uint64_t frame, uint64_t *id)
{
    const AVFrameSideData *sd = av_frame_get_side_data((AVFrame *)(uintptr_t)frame, AV_FRAME_DATA_VIEW_ID);
    *id = (unsigned)(sd ? *(const int *)sd->data : 0);
    return true;
}

bool vdec_views_map_entry(uint64_t dp, uint64_t i, uint64_t *id, uint64_t *mask)
{
    DecoderPriv *d = (DecoderPriv *)(uintptr_t)dp;
    *id = d->view_map[i].id;
    *mask = d->view_map[i].out_mask;
    return true;
}

bool vdec_views_store_mask(uint64_t frame, uint64_t mask)
{
    ((AVFrame *)(uintptr_t)frame)->opaque = (void *)(uintptr_t)mask;
    return true;
}

bool vdec_views_default_buffer(uint64_t ctx, uint64_t frame, uint64_t flags, uint64_t *code)
{
    *code = avcodec_default_get_buffer2((AVCodecContext *)(uintptr_t)ctx, (AVFrame *)(uintptr_t)frame, flags);
    return true;
}

bool vdec_views_by_type(uint64_t type, uint64_t *dev)
{
    *dev = (uintptr_t)hw_device_get_by_type(type);
    return true;
}

bool vdec_views_by_name(uint64_t name, uint64_t *dev)
{
    *dev = (uintptr_t)hw_device_get_by_name((const char *)(uintptr_t)name);
    return true;
}

bool vdec_views_device_type(uint64_t dev, uint64_t *type)
{
    *type = ((HWDevice *)(uintptr_t)dev)->type;
    return true;
}

bool vdec_views_init_device(uint64_t type, uint64_t name, uint64_t *code, uint64_t *dev)
{
    HWDevice *d = NULL;
    *code = hw_device_init_from_type(type, (const char *)(uintptr_t)name, &d);
    *dev = (uintptr_t)d;
    return true;
}

bool vdec_views_set_type(uint64_t dp, uint64_t type)
{
    ((DecoderPriv *)(uintptr_t)dp)->hwaccel_device_type = type;
    return true;
}

bool vdec_views_disable(uint64_t dp)
{
    ((DecoderPriv *)(uintptr_t)dp)->hwaccel_id = HWACCEL_NONE;
    return true;
}

bool vdec_views_device_ref(uint64_t dp, uint64_t dev, uint64_t *okay)
{
    AVCodecContext *ctx = ((DecoderPriv *)(uintptr_t)dp)->dec_ctx;
    ctx->hw_device_ctx = av_buffer_ref(((HWDevice *)(uintptr_t)dev)->device_ref);
    *okay = !!ctx->hw_device_ctx;
    return true;
}

bool vdec_views_from_codec(uint64_t codec, uint64_t *dev)
{
    *dev = (uintptr_t)hw_device_match_by_codec((const AVCodec *)(uintptr_t)codec);
    return true;
}
