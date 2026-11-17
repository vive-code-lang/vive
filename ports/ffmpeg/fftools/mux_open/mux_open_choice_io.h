/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked output setup. */

bool vmo_choice_request(uint64_t options, uint64_t format, uint64_t stream, uint64_t output, uint64_t *kind, uint64_t *name)
{
    const OptionsContext *o = (const OptionsContext *)(uintptr_t)options;
    OutputStream *ost = &((MuxStream *)(uintptr_t)stream)->ost;
    const char *codec_name = NULL;
    *(const AVCodec **)(uintptr_t)output = NULL;
    opt_match_per_stream_str(ost, &o->codec_names, (AVFormatContext *)(uintptr_t)format, ost->st, &codec_name);
    *kind = ost->type;
    *name = (uintptr_t)codec_name;
    return true;
}

bool vmo_choice_copy(uint64_t name, uint64_t *yes)
{
    *yes = !strcmp((const char *)(uintptr_t)name, "copy");
    return true;
}

bool vmo_choice_unsupported(uint64_t stream, uint64_t name, uint64_t kind)
{
    OutputStream *ost = &((MuxStream *)(uintptr_t)stream)->ost;
    av_log(ost, AV_LOG_FATAL, "Encoder '%s' specified, but only '-codec copy' supported for %s streams\n",
           (const char *)(uintptr_t)name, av_get_media_type_string(kind));
    return true;
}

bool vmo_choice_guess(uint64_t format, uint64_t stream, uint64_t output, uint64_t *found)
{
    MuxStream *ms = (MuxStream *)(uintptr_t)stream;
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)format;
    const AVCodec **enc = (const AVCodec **)(uintptr_t)output;
    ms->par_in->codec_id = av_guess_codec(s->oformat, NULL, s->url, NULL, ms->ost.type);
    *enc = avcodec_find_encoder(ms->par_in->codec_id);
    *found = !!*enc;
    return true;
}

bool vmo_choice_missing(uint64_t format, uint64_t stream)
{
    MuxStream *ms = (MuxStream *)(uintptr_t)stream;
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)format;
    av_log(&ms->ost, AV_LOG_FATAL, "Automatic encoder selection failed "
           "Default encoder for format %s (codec %s) is probably disabled. Please choose an encoder manually.\n",
           s->oformat->name, avcodec_get_name(ms->par_in->codec_id));
    return true;
}

bool vmo_choice_find(uint64_t stream, uint64_t name, uint64_t kind, uint64_t output, uint64_t *code)
{
    OutputStream *ost = &((MuxStream *)(uintptr_t)stream)->ost;
    *code = find_codec(ost, (const char *)(uintptr_t)name, kind, 1, (const AVCodec **)(uintptr_t)output);
    return true;
}

bool vmo_choice_store(uint64_t stream, uint64_t output)
{
    ((MuxStream *)(uintptr_t)stream)->par_in->codec_id = (*(const AVCodec **)(uintptr_t)output)->id;
    return true;
}

bool vmo_matrix_coefficient(uint64_t dst, uint64_t index, uint64_t text)
{
    ((uint16_t *)(uintptr_t)dst)[index] = atoi((const char *)(uintptr_t)text);
    return true;
}

bool vmo_matrix_comma(uint64_t text, uint64_t *next)
{
    *next = (uintptr_t)strchr((const char *)(uintptr_t)text, ',');
    return true;
}

bool vmo_matrix_invalid(uint64_t log, uint64_t spec, uint64_t index)
{
    av_log((void *)(uintptr_t)log, AV_LOG_FATAL, "Syntax error in matrix \"%s\" at coeff %d\n",
           (const char *)(uintptr_t)spec, (int)index);
    return true;
}

bool vmo_choice_pixel_at(uint64_t formats, uint64_t index, uint64_t *pixel)
{
    *pixel = ((const enum AVPixelFormat *)(uintptr_t)formats)[index];
    return true;
}

bool vmo_choice_alpha(uint64_t target, uint64_t *alpha)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(target);
    *alpha = desc && desc->nb_components % 2 == 0;
    return true;
}

bool vmo_choice_pixel_formats(uint64_t ctx, uint64_t *formats, uint64_t *code)
{
    const enum AVPixelFormat *pixels = NULL;
    *code = avcodec_get_supported_config((const AVCodecContext *)(uintptr_t)ctx, NULL,
                                         AV_CODEC_CONFIG_PIX_FORMAT, 0, (const void **)&pixels, NULL);
    *formats = (uintptr_t)pixels;
    return true;
}

bool vmo_choice_best_pixel(uint64_t best, uint64_t pixel, uint64_t target, uint64_t alpha, uint64_t *selected)
{
    *selected = av_find_best_pix_fmt_of_2(best, pixel, target, alpha, NULL);
    return true;
}

bool vmo_choice_warn_pixel(uint64_t ctx, uint64_t target, uint64_t selected)
{
    const AVCodecContext *avctx = (const AVCodecContext *)(uintptr_t)ctx;
    av_log(NULL, AV_LOG_WARNING, "Incompatible pixel format '%s' for codec '%s', auto-selecting format '%s'\n",
           av_get_pix_fmt_name(target), avctx->codec->name, av_get_pix_fmt_name(selected));
    return true;
}
