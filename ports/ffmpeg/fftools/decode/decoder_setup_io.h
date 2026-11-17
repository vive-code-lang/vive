/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked decoder. */

bool vdec_setup_alloc_decoder(uint64_t *dp)
{
    *dp = (uintptr_t)av_mallocz(sizeof(DecoderPriv));
    return true;
}

bool vdec_setup_alloc_item(uint64_t dp, uint64_t which, uint64_t i, uint64_t *item)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    switch (which) {
    case 0: *item = (uintptr_t)(p->frame = av_frame_alloc()); break;
    case 1: *item = (uintptr_t)(p->pkt = av_packet_alloc()); break;
    case 2: *item = (uintptr_t)(p->sub_prev[i] = av_frame_alloc()); break;
    default: *item = (uintptr_t)(p->sub_heartbeat = av_frame_alloc());
    }
    return true;
}

bool vdec_setup_defaults(uint64_t dp)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    p->index = -1;
    p->dec.class = &dec_class;
    p->last_filter_in_rescale_delta = AV_NOPTS_VALUE;
    p->last_frame_pts = AV_NOPTS_VALUE;
    p->last_frame_tb = (AVRational){1,1};
    p->hwaccel_pix_fmt = AV_PIX_FMT_NONE;
    return true;
}

bool vdec_setup_register_dec(uint64_t sch, uint64_t dp, uint64_t end, uint64_t *code)
{
    *code = sch_add_dec((Scheduler *)(uintptr_t)sch, decoder_thread, (DecoderPriv *)(uintptr_t)dp, end);
    return true;
}

bool vdec_setup_attach_scheduler(uint64_t dp, uint64_t sch, uint64_t idx)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    p->sch = (Scheduler *)(uintptr_t)sch;
    p->sch_idx = idx;
    return true;
}

bool vdec_setup_release_fixed(uint64_t dp)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    avcodec_free_context(&p->dec_ctx);
    av_frame_free(&p->frame);
    av_frame_free(&p->frame_tmp_ref);
    av_packet_free(&p->pkt);
    av_dict_free(&p->standalone_init.opts);
    return true;
}

bool vdec_setup_release_previous(uint64_t dp, uint64_t i)
{
    av_frame_free(&((DecoderPriv *)(uintptr_t)dp)->sub_prev[i]);
    return true;
}

bool vdec_setup_release_storage(uint64_t dp, uint64_t address)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    av_frame_free(&p->sub_heartbeat);
    av_freep(&p->parent_name);
    av_freep(&p->views_requested);
    av_freep(&p->view_map);
    av_freep((Decoder **)(uintptr_t)address);
    return true;
}

bool vdec_setup_dispose(uint64_t dp)
{
    Decoder *p = (Decoder *)(uintptr_t)dp;
    dec_free(&p);
    return true;
}

bool vdec_setup_install(uint64_t dp, uint64_t opts, uint64_t *name, uint64_t *flags, uint64_t *media)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    const DecoderOpts *o = (const DecoderOpts *)(uintptr_t)opts;
    p->flags = o->flags;
    p->log_parent = o->log_parent;
    p->dec.type = o->codec->type;
    p->framerate_in = o->framerate;
    p->hwaccel_id = o->hwaccel_id;
    p->hwaccel_device_type = o->hwaccel_device_type;
    p->hwaccel_output_format = o->hwaccel_output_format;
    snprintf(p->log_name, sizeof(p->log_name), "dec:%s", o->codec->name);
    p->parent_name = av_strdup(o->name ? o->name : "");
    *name = (uintptr_t)p->parent_name;
    *flags = p->flags;
    *media = p->dec.type;
    return true;
}

bool vdec_setup_new_context(uint64_t dp, uint64_t opts, uint64_t *ctx)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    const DecoderOpts *o = (const DecoderOpts *)(uintptr_t)opts;
    p->sar_override = o->par->sample_aspect_ratio;
    *ctx = (uintptr_t)(p->dec_ctx = avcodec_alloc_context3(o->codec));
    return true;
}

bool vdec_setup_parameters(uint64_t ctx, uint64_t opts, uint64_t *code)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    const DecoderOpts *o = (const DecoderOpts *)(uintptr_t)opts;
    *code = avcodec_parameters_to_context(c,o->par);
    return true;
}

bool vdec_setup_callbacks(uint64_t dp, uint64_t ctx, uint64_t opts)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    const DecoderOpts *o = (const DecoderOpts *)(uintptr_t)opts;
    c->opaque = (DecoderPriv *)(uintptr_t)dp;
    c->get_format = get_format;
    c->get_buffer2 = get_buffer;
    c->pkt_timebase = o->time_base;
    return true;
}

bool vdec_setup_thread_option(uint64_t dict, uint64_t *has)
{
    *has = !!av_dict_get(*(AVDictionary **)(uintptr_t)dict, "threads", NULL, 0);
    return true;
}

bool vdec_setup_default_threads(uint64_t dict)
{
    av_dict_set((AVDictionary **)(uintptr_t)dict, "threads", "auto", 0);
    return true;
}

bool vdec_setup_hw_setup(uint64_t dp, uint64_t opts, uint64_t *code)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    const DecoderOpts *o = (const DecoderOpts *)(uintptr_t)opts;
    *code = hw_device_setup_for_decode(p, o->codec, o->hwaccel_device);
    return true;
}

bool vdec_setup_apply_opts(uint64_t ctx, uint64_t dict, uint64_t *code)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    *code = av_opt_set_dict2(c,(AVDictionary **)(uintptr_t)dict,AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool vdec_setup_check_options(uint64_t dict, uint64_t *code)
{
    *code = check_avoptions(*(AVDictionary **)(uintptr_t)dict);
    return true;
}

bool vdec_setup_opaque_copy(uint64_t ctx)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    c->flags |= AV_CODEC_FLAG_COPY_OPAQUE;
    return true;
}

bool vdec_setup_exact(uint64_t ctx)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    c->flags |= AV_CODEC_FLAG_BITEXACT;
    return true;
}

bool vdec_setup_open_codec(uint64_t dp, uint64_t ctx, uint64_t opts, uint64_t *code)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    const DecoderOpts *o = (const DecoderOpts *)(uintptr_t)opts;
    p->apply_cropping = c->apply_cropping;
    c->apply_cropping = 0;
    *code = avcodec_open2(c, o->codec, NULL);
    return true;
}

bool vdec_setup_hw_buffers(uint64_t ctx, uint64_t *hw, uint64_t *extra)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    *hw = (uintptr_t)c->hw_device_ctx;
    *extra = c->extra_hw_frames;
    return true;
}

bool vdec_setup_set_extra(uint64_t ctx, uint64_t extra)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    c->extra_hw_frames = extra;
    return true;
}

bool vdec_setup_subtitle_header(uint64_t dp, uint64_t ctx)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    p->dec.subtitle_header = c->subtitle_header;
    p->dec.subtitle_header_size = c->subtitle_header_size;
    return true;
}

bool vdec_setup_audio_layout(uint64_t ctx, uint64_t frame, uint64_t *code)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->format = c->sample_fmt;
    f->sample_rate = c->sample_rate;
    *code = av_channel_layout_copy(&f->ch_layout,&c->ch_layout);
    return true;
}

bool vdec_setup_video_params(uint64_t ctx, uint64_t frame)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->format = c->pix_fmt;
    f->width = c->width;
    f->height = c->height;
    f->sample_aspect_ratio = c->sample_aspect_ratio;
    f->colorspace = c->colorspace;
    f->color_range = c->color_range;
    f->alpha_mode = c->alpha_mode;
    return true;
}

bool vdec_setup_side_data(uint64_t ctx, uint64_t frame, uint64_t *code)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_frame_side_data_free(&f->side_data,&f->nb_side_data);
    *code = clone_side_data(&f->side_data,&f->nb_side_data,c->decoded_side_data,c->nb_decoded_side_data,0);
    return true;
}

bool vdec_setup_timebase(uint64_t ctx, uint64_t frame)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->time_base = c->pkt_timebase;
    return true;
}

bool vdec_setup_ctx_type(uint64_t ctx, uint64_t *media)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    *media = c->codec_type;
    return true;
}

bool vdec_setup_input_flags(uint64_t opts, uint64_t *flags)
{
    const DecoderOpts *o = (const DecoderOpts *)(uintptr_t)opts;
    *flags = o->flags;
    return true;
}

bool vdec_setup_allocate(uint64_t sch, uint64_t end, uint64_t *code, uint64_t *dp)
{
    DecoderPriv *p = NULL;
    *code = dec_alloc(&p,(Scheduler *)(uintptr_t)sch,end);
    *dp = (uintptr_t)p;
    return true;
}

bool vdec_setup_manual(uint64_t dp, uint64_t dict)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    multiview_check_manual(p,*(AVDictionary **)(uintptr_t)dict);
    return true;
}

bool vdec_setup_open_dec(uint64_t dp, uint64_t dict, uint64_t opts, uint64_t frame, uint64_t *code)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    const DecoderOpts *o = (const DecoderOpts *)(uintptr_t)opts;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *code = dec_open(p,(AVDictionary **)(uintptr_t)dict,o,f);
    return true;
}

bool vdec_setup_publish(uint64_t dp, uint64_t address, uint64_t *idx)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *(Decoder **)(uintptr_t)address = &p->dec;
    *idx = p->sch_idx;
    return true;
}

bool vdec_setup_grow_decoders(uint64_t dp, uint64_t *code)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    p->index = nb_decoders;
    *code = GROW_ARRAY(decoders, nb_decoders);
    return true;
}

bool vdec_setup_store_decoder(uint64_t dp)
{
    decoders[nb_decoders - 1] = (Decoder *)(uintptr_t)dp;
    return true;
}

bool vdec_setup_file_index(uint64_t arg, uint64_t *index, uint64_t *end, uint64_t *size)
{
    char *p;
    *index = (int)strtol((const char *)(uintptr_t)arg,&p,0);
    *end = (uintptr_t)p;
    *size = nb_output_files;
    return true;
}

bool vdec_setup_stream_index(uint64_t file, uint64_t rest, uint64_t *index, uint64_t *size)
{
    *index = (int)strtol((const char *)(uintptr_t)rest + 1,NULL,0);
    *size = output_files[file]->nb_streams;
    return true;
}

bool vdec_setup_stream(uint64_t file, uint64_t index, uint64_t *encoder, uint64_t *media)
{
    OutputStream *s = output_files[file]->streams[index];
    *encoder = (uintptr_t)s->enc;
    *media = s->type;
    return true;
}

bool vdec_setup_loopback(uint64_t dp, uint64_t encoder, uint64_t media, uint64_t *code)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    p->dec.type = media;
    *code = enc_loopback((Encoder *)(uintptr_t)encoder);
    return true;
}

bool vdec_setup_connect(uint64_t dp, uint64_t sch, uint64_t index, uint64_t *code)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *code = sch_connect((Scheduler *)(uintptr_t)sch, SCH_ENC((unsigned)index), SCH_DEC_IN(p->sch_idx));
    return true;
}

bool vdec_setup_copy_dict(uint64_t dp, uint64_t opts, uint64_t *code, uint64_t *dict)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *code = av_dict_copy(&p->standalone_init.opts, ((OptionsContext *)(uintptr_t)opts)->g->codec_opts, 0);
    *dict = (uintptr_t)&p->standalone_init.opts;
    return true;
}

bool vdec_setup_names(uint64_t opts, uint64_t *count)
{
    *count = ((OptionsContext *)(uintptr_t)opts)->codec_names.nb_opt;
    return true;
}

bool vdec_setup_select_codec(uint64_t dp, uint64_t opts, uint64_t i, uint64_t *codec, uint64_t *name)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    const char *n = ((OptionsContext *)(uintptr_t)opts)->codec_names.opt[i].u.str;
    *codec = (uintptr_t)(p->standalone_init.codec = avcodec_find_decoder_by_name(n));
    *name = (uintptr_t)n;
    return true;
}

bool vdec_setup_filter_name(uint64_t dp, uint64_t opts, uint64_t *name)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    InputFilterOptions *o = (InputFilterOptions *)(uintptr_t)opts;
    char name_buf[16];
    snprintf(name_buf,sizeof(name_buf),"dec%d",p->index);
    *name = (uintptr_t)(o->name = av_strdup(name_buf));
    return true;
}

bool vdec_setup_request_view(uint64_t dp, uint64_t vs, uint64_t src, uint64_t *code)
{
    *code = dec_request_view((Decoder *)(uintptr_t)dp,(const ViewSpecifier *)(uintptr_t)vs,(SchedulerNode *)(uintptr_t)src);
    return true;
}

bool vdec_setup_message(uint64_t dp, uint64_t event, uint64_t a, uint64_t b)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    switch (event) {
    case 0: av_log(p, AV_LOG_ERROR, "Error initializing the decoder context.\n"); break;
    case 1: av_log(p, AV_LOG_ERROR, "Hardware device setup failed for decoder: %s\n", av_err2str((int)a)); break;
    case 2: av_log(p, AV_LOG_ERROR, "Error applying decoder options: %s\n", av_err2str((int)a)); break;
    case 3: av_log(p, AV_LOG_ERROR, "Error while opening decoder: %s\n", av_err2str((int)a)); break;
    case 4: av_log(p, AV_LOG_ERROR, "Invalid output file index '%d' in %s\n", (int)a, (const char *)(uintptr_t)b); break;
    case 5: av_log(p, AV_LOG_ERROR, "Invalid output stream index '%d' in %s\n", (int)a, (const char *)(uintptr_t)b); break;
    case 6: av_log(p, AV_LOG_ERROR, "Output stream %s has no encoder\n", (const char *)(uintptr_t)a); break;
    case 7: av_log(p, AV_LOG_ERROR, "No such decoder: %s\n", (const char *)(uintptr_t)a); break;
    }
    return true;
}
