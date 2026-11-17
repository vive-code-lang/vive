/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vctrl_preferred(uint64_t h, uint64_t pixel, uint64_t *desired, uint64_t *codec)
{
    *codec = v4_context(h)->video_codec_id;
    *desired = ff_fmt_ff2v4l((int)pixel, *codec);
    return true;
}

bool ff_vctrl_try_format(uint64_t h, uint64_t wire, uint64_t *code)
{
    struct video_data *s = v4_state(h);
    *code = device_init(v4_context(h), &s->width, &s->height, wire);
    return true;
}

bool ff_vctrl_format(uint64_t index, uint64_t *kind, uint64_t *wire)
{
    const struct fmt_map *row = &ff_fmt_conversion_table[index];
    *kind = row->codec_id; *wire = row->v4l2_fmt;
    return true;
}

bool ff_vctrl_identified(uint64_t wire, uint64_t *kind) { *kind = ff_fmt_v4l2codec(wire); return true; }

bool ff_vctrl_stream(uint64_t h, uint64_t *st)
{
    *st = (uintptr_t)avformat_new_stream(v4_context(h), NULL);
    return true;
}

bool ff_vctrl_connect(uint64_t h, uint64_t *fd)
{
    AVFormatContext *ctx = v4_context(h);
    struct video_data *s = ctx->priv_data;
#if CONFIG_LIBV4L2
    if (s->use_libv4l2)
        v4l2_log_file = fopen("/dev/null", "w");
#endif
    s->fd = device_open(ctx, ctx->url);
    *fd = s->fd;
    return true;
}

bool ff_vctrl_config(uint64_t h, uint64_t *channel, uint64_t *formats, uint64_t *standards,
                     uint64_t *width, uint64_t *height)
{
    struct video_data *s = v4_state(h);
    *channel = s->channel; *formats = s->list_format; *standards = s->list_standard;
    *width = s->width; *height = s->height;
    return true;
}

bool ff_vctrl_channel(uint64_t h, uint64_t set, uint64_t *code)
{
    struct video_data *s = v4_state(h);
    *code = s->ioctl_f(s->fd, set ? VIDIOC_S_INPUT : VIDIOC_G_INPUT, &s->channel) < 0 ? AVERROR(errno) : 0;
    return true;
}

bool ff_vctrl_input(uint64_t h, uint64_t *code)
{
    struct video_data *s = v4_state(h);
    struct v4l2_input in = {.index = s->channel};
    *code = s->ioctl_f(s->fd, VIDIOC_ENUMINPUT, &in) < 0 ? AVERROR(errno) : 0;
    s->std_id = in.std;
    return true;
}

bool ff_vctrl_display(uint64_t h, uint64_t formats, uint64_t standards)
{
    if (formats)
        list_formats(v4_context(h), formats);
    else if (standards)
        list_standards(v4_context(h));
    return true;
}

bool ff_vctrl_option_pixel(uint64_t h, uint64_t handle, uint64_t *code, uint64_t *pixel)
{
    struct video_data *s = v4_state(h);
    AVStream *st = (void *)(uintptr_t)handle;
    avpriv_set_pts_info(st, 64, 1, 1000000);
    *code = 0; *pixel = (int)AV_PIX_FMT_NONE;
    if (s->pixel_format) {
        const AVCodecDescriptor *desc = avcodec_descriptor_get_by_name(s->pixel_format);
        if (desc) v4_context(h)->video_codec_id = desc->id;
        *pixel = (int)av_get_pix_fmt(s->pixel_format);
        if (!desc && (int)*pixel == AV_PIX_FMT_NONE) {
            av_log(v4_context(h), AV_LOG_ERROR, "No such input format: %s.\n", s->pixel_format);
            *code = AVERROR(EINVAL);
        }
    }
    return true;
}

bool ff_vctrl_default_dimensions(uint64_t h, uint64_t *code)
{
    struct video_data *s = v4_state(h);
    struct v4l2_format fmt = {.type = s->buf_type};
    *code = s->ioctl_f(s->fd, VIDIOC_G_FMT, &fmt) < 0 ? AVERROR(errno) : 0;
    s->width = fmt.fmt.pix.width; s->height = fmt.fmt.pix.height;
    return true;
}

bool ff_vctrl_setup(uint64_t h, uint64_t pixel, uint64_t *code, uint64_t *wire, uint64_t *codec)
{
    return vive_v4ctrl_negotiate(h, pixel, AVERROR(EINVAL), code, wire, codec);
}

bool ff_vctrl_descriptor(uint64_t h, uint64_t codec, uint64_t wire, uint64_t *code)
{
    AVFormatContext *ctx = v4_context(h);
    struct video_data *s = v4_state(h);
    if (ctx->video_codec_id == AV_CODEC_ID_NONE)
        ctx->video_codec_id = codec;
    *code = av_image_check_size(s->width, s->height, 0, ctx);
    s->pixelformat = wire;
    return true;
}

bool ff_vctrl_timing(uint64_t h, uint64_t *code) { *code = v4l2_set_parameters(v4_context(h)); return true; }

bool ff_vctrl_frame_shape(uint64_t h, uint64_t handle, uint64_t wire, uint64_t codec)
{
    AVStream *st = (void *)(uintptr_t)handle;
    struct video_data *s = v4_state(h);
    st->codecpar->format = ff_fmt_v4l2ff(wire, codec);
    if (st->codecpar->format != AV_PIX_FMT_NONE)
        s->frame_size = av_image_get_buffer_size(st->codecpar->format, s->width, s->height, 1);
    return true;
}

bool ff_vctrl_make_pool(uint64_t h, uint64_t *code) { *code = mmap_init(v4_context(h)); return true; }
bool ff_vctrl_start(uint64_t h, uint64_t *code) { *code = mmap_start(v4_context(h)); return true; }

bool ff_vctrl_ready(uint64_t h, uint64_t handle, uint64_t wire, uint64_t codec)
{
    struct video_data *s = v4_state(h);
    AVStream *st = (void *)(uintptr_t)handle;
    s->top_field_first = first_field(s);
    st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
    st->codecpar->codec_id = codec;
    if (codec == AV_CODEC_ID_RAWVIDEO)
        st->codecpar->codec_tag = avcodec_pix_fmt_to_codec_tag(st->codecpar->format);
    else if (codec == AV_CODEC_ID_H264)
        avpriv_stream_set_need_parsing(st, AVSTREAM_PARSE_FULL_ONCE);
    if (wire == V4L2_PIX_FMT_YVU420) st->codecpar->codec_tag = MKTAG('Y','V','1','2');
    if (wire == V4L2_PIX_FMT_YVU410) st->codecpar->codec_tag = MKTAG('Y','V','U','9');
    st->codecpar->width = s->width; st->codecpar->height = s->height;
    if (st->avg_frame_rate.den)
        st->codecpar->bit_rate = s->frame_size * av_q2d(st->avg_frame_rate) * 8;
    return true;
}

static int v4l2_read_probe(const AVProbeData *probe)
{
    uint64_t score;
    return vive_v4ctrl_probe((const uint8_t *)probe->filename, strlen(probe->filename), &score) ? score : 0;
}

static int v4ctrl_read_header(AVFormatContext *ctx)
{
    uint64_t ret;
    return vive_v4ctrl_header((uintptr_t)ctx, AVERROR(ENOMEM), AVERROR_EXIT, &ret) ? (int)ret : AVERROR_BUG;
}
