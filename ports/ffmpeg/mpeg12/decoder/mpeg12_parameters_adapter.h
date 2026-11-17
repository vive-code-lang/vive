/* SPDX-License-Identifier: LGPL-2.1-or-later */
static enum AVPixelFormat mpeg_get_pixelformat(AVCodecContext *av)
{
    Mpeg1Context *s = av->priv_data;
    static const enum AVPixelFormat *const lists[] = {
        NULL, mpeg1_hwaccel_pixfmt_list_420, mpeg2_hwaccel_pixfmt_list_420,
        mpeg12_pixfmt_list_422, mpeg12_pixfmt_list_444
    };
    uint64_t family;
    vive_mpeg12_output_format(s->slice.c.chroma_format, av->codec_id == AV_CODEC_ID_MPEG1VIDEO,
                              CONFIG_GRAY && (av->flags & AV_CODEC_FLAG_GRAY), &family);
    return family ? ff_get_format(av, lists[family]) : AV_PIX_FMT_GRAY8;
}

static int mpeg_decode_postinit(AVCodecContext *av)
{
    Mpeg1Context *s = av->priv_data;
    MPVContext *c = &s->slice.c;
    int mpeg1 = av->codec_id == AV_CODEC_ID_MPEG1VIDEO;
    uint64_t n, d, reset;
    if (!vive_mpeg12_sample_aspect(MPEG12_IN(ff_mpeg1_aspect), MPEG12_IN(ff_mpeg2_aspect), s->aspect_ratio_info,
                                   c->width, c->height, s->pan_scan.width, s->pan_scan.height,
                                   mpeg1, HAVE_BIGENDIAN, &n, &d))
        return AVERROR_INVALIDDATA;
    av->sample_aspect_ratio = (AVRational){(int)n, (int)d};
    if (av_image_check_sar(c->width, c->height, av->sample_aspect_ratio) < 0) {
        av_log(av, AV_LOG_WARNING, "ignoring invalid SAR: %u/%u\n",
               av->sample_aspect_ratio.num, av->sample_aspect_ratio.den);
        av->sample_aspect_ratio = (AVRational){0, 1};
    }
    vive_mpeg12_reconfigure(c->context_initialized, av->coded_width, av->coded_height, s->save_chroma_format,
                            s->save_progressive_seq, c->width, c->height, c->chroma_format, c->progressive_sequence, &reset);
    if (!reset)
        return 0;
    if (c->context_initialized)
        ff_mpv_common_end(c);
    int ret = ff_set_dimensions(av, c->width, c->height);
    if (ret < 0)
        return ret;
    uint64_t target, location;
    if (!vive_mpeg12_stream_timing((const uint8_t *)ff_mpeg12_frame_rate_tab, 16 * sizeof(*ff_mpeg12_frame_rate_tab), s->frame_rate_index,
                                   s->frame_rate_ext.num, s->frame_rate_ext.den, s->bit_rate, s->vbv_delay,
                                   mpeg1, av->codec_id == AV_CODEC_ID_MPEG2VIDEO, c->chroma_format, HAVE_BIGENDIAN,
                                   &n, &d, &target, &location))
        return AVERROR_INVALIDDATA;
    if (target == 2) av->rc_max_rate = s->bit_rate;
    if (target == 1) av->bit_rate = s->bit_rate;
    s->save_progressive_seq = c->progressive_sequence;
    s->save_chroma_format = c->chroma_format;
    av->has_b_frames = !c->low_delay;
    static const enum AVChromaLocation positions[] = { AVCHROMA_LOC_CENTER, AVCHROMA_LOC_LEFT, AVCHROMA_LOC_TOPLEFT };
    av->chroma_sample_location = positions[location];
    av->framerate = (AVRational){(int)n, (int)d};
    av->pix_fmt = mpeg_get_pixelformat(av);
    if ((ret = ff_mpv_common_init(c)) < 0)
        return ret;
    if (!av->lowres)
        for (int i = 0; i < c->slice_context_count; i++)
            ff_mpv_framesize_disable(&c->thread_context[i]->sc);
    return 0;
}
