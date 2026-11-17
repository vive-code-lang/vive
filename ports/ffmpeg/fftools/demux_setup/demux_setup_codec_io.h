/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked input setup. */

bool vds_codec_name(uint64_t opts, uint64_t log, uint64_t format, uint64_t stream, uint64_t *name, uint64_t *kind, uint64_t *id)
{
    AVStream *st = (AVStream *)(uintptr_t)stream;
    const char *selected = NULL;
    opt_match_per_stream_str((void *)(uintptr_t)log, &((const OptionsContext *)(uintptr_t)opts)->codec_names,
                             (AVFormatContext *)(uintptr_t)format, st, &selected);
    *name = (uintptr_t)selected;
    *kind = st->codecpar->codec_type;
    *id = st->codecpar->codec_id;
    return true;
}

bool vds_codec_find(uint64_t name, uint64_t kind, uint64_t out, uint64_t *code)
{
    *code = find_codec(NULL, (const char *)(uintptr_t)name, kind, 0, (const AVCodec **)(uintptr_t)out);
    return true;
}

bool vds_codec_named(uint64_t stream, uint64_t out, uint64_t *recast, uint64_t *current, uint64_t *selected)
{
    AVCodecParameters *par = ((AVStream *)(uintptr_t)stream)->codecpar;
    const AVCodec *codec = *(const AVCodec **)(uintptr_t)out;
    par->codec_id = codec->id;
    *recast = recast_media;
    *current = par->codec_type;
    *selected = codec->type;
    return true;
}

bool vds_codec_recast(uint64_t stream, uint64_t kind)
{
    ((AVStream *)(uintptr_t)stream)->codecpar->codec_type = kind;
    return true;
}

bool vds_codec_next(uint64_t cursor, uint64_t *codec, uint64_t *next)
{
    void *iterator = (void *)(uintptr_t)cursor;
    *codec = (uintptr_t)av_codec_iterate(&iterator);
    *next = (uintptr_t)iterator;
    return true;
}

bool vds_codec_id(uint64_t codec, uint64_t *id)
{
    *id = ((const AVCodec *)(uintptr_t)codec)->id;
    return true;
}

bool vds_codec_is_decoder(uint64_t codec, uint64_t *yes)
{
    *yes = av_codec_is_decoder((const AVCodec *)(uintptr_t)codec);
    return true;
}

bool vds_codec_config(uint64_t codec, uint64_t index, uint64_t *config, uint64_t *device)
{
    const AVCodecHWConfig *c = avcodec_get_hw_config((const AVCodec *)(uintptr_t)codec, (int)index);
    *config = (uintptr_t)c;
    *device = c ? c->device_type : AV_HWDEVICE_TYPE_NONE;
    return true;
}

bool vds_codec_select_hardware(uint64_t log, uint64_t out, uint64_t codec, uint64_t device)
{
    const AVCodec *c = (const AVCodec *)(uintptr_t)codec;
    av_log((void *)(uintptr_t)log, AV_LOG_VERBOSE, "Selecting decoder '%s' because of requested hwaccel method %s\n",
           c->name, av_hwdevice_get_type_name(device));
    *(const AVCodec **)(uintptr_t)out = c;
    return true;
}

bool vds_codec_default(uint64_t id, uint64_t out)
{
    *(const AVCodec **)(uintptr_t)out = avcodec_find_decoder(id);
    return true;
}

bool vds_layout_read(uint64_t par, uint64_t *unspecified, uint64_t *channels)
{
    AVChannelLayout *layout = &((AVCodecParameters *)(uintptr_t)par)->ch_layout;
    *unspecified = layout->order == AV_CHANNEL_ORDER_UNSPEC;
    *channels = layout->nb_channels;
    return true;
}

bool vds_layout_default(uint64_t par, uint64_t channels, uint64_t *unspecified)
{
    AVChannelLayout *layout = &((AVCodecParameters *)(uintptr_t)par)->ch_layout;
    av_channel_layout_default(layout, (int)channels);
    *unspecified = layout->order == AV_CHANNEL_ORDER_UNSPEC;
    return true;
}

bool vds_layout_report(uint64_t stream, uint64_t par)
{
    char name[256];
    av_channel_layout_describe(&((AVCodecParameters *)(uintptr_t)par)->ch_layout, name, sizeof(name));
    av_log((InputStream *)(uintptr_t)stream, AV_LOG_WARNING, "Guessed Channel Layout: %s\n", name);
    return true;
}

bool vds_codec_next_stream(uint64_t prev, uint64_t *stream)
{
    *stream = (uintptr_t)ist_iter((InputStream *)(uintptr_t)prev);
    return true;
}

bool vds_codec_selection(uint64_t stream, uint64_t *kind, uint64_t *discard, uint64_t *user_discard)
{
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    *kind = ist->par->codec_type;
    *discard = ds_from_ist(ist)->discard;
    *user_discard = ist->user_set_discard;
    return true;
}

bool vds_matrix_options(uint64_t opts, uint64_t format, uint64_t stream, uint64_t *rotation, uint64_t *hflip, uint64_t *vflip)
{
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    const OptionsContext *o = (const OptionsContext *)(uintptr_t)opts;
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)format;
    double angle = DBL_MAX;
    int h = -1, v = -1;
    opt_match_per_stream_dbl(ist, &o->display_rotations, ctx, ist->st, &angle);
    opt_match_per_stream_int(ist, &o->display_hflips, ctx, ist->st, &h);
    opt_match_per_stream_int(ist, &o->display_vflips, ctx, ist->st, &v);
    memcpy(rotation, &angle, sizeof(angle));
    *hflip = h;
    *vflip = v;
    return true;
}

bool vds_matrix_storage(uint64_t stream, uint64_t *data)
{
    AVCodecParameters *par = ((InputStream *)(uintptr_t)stream)->st->codecpar;
    AVPacketSideData *sd = av_packet_side_data_new(&par->coded_side_data, &par->nb_coded_side_data,
                                                  AV_PKT_DATA_DISPLAYMATRIX, sizeof(int32_t) * 9, 0);
    *data = (uintptr_t)(sd ? sd->data : NULL);
    return true;
}

bool vds_matrix_failure(uint64_t stream)
{
    av_log((InputStream *)(uintptr_t)stream, AV_LOG_FATAL, "Failed to generate a display matrix!\n");
    return true;
}

bool vds_matrix_rotate(uint64_t data, uint64_t bits)
{
    double angle;
    memcpy(&angle, &bits, sizeof(angle));
    av_display_rotation_set((int32_t *)(uintptr_t)data, angle);
    return true;
}

bool vds_matrix_flip(uint64_t data, uint64_t hflip, uint64_t vflip)
{
    av_display_matrix_flip((int32_t *)(uintptr_t)data, (int)hflip, (int)vflip);
    return true;
}

bool vds_matrix_force(uint64_t stream)
{
    ds_from_ist((InputStream *)(uintptr_t)stream)->force_display_matrix = 1;
    return true;
}
