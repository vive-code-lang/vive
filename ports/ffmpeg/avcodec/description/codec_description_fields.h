/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_cd_media(uint64_t j,uint64_t *kind,uint64_t *media,uint64_t *codec,uint64_t *bound,
                      uint64_t *profile,uint64_t *refs,uint64_t *tag)
{
    const AVCodecContext *s=CD_JOB(j)->codec;
    *media=CD_WORD(av_get_media_type_string(s->codec_type));
    *codec=CD_WORD(avcodec_get_name(s->codec_id));*profile=CD_WORD(avcodec_profile_name(s->codec_id,s->profile));
    *kind=CD_SIGN(s->codec_type);*bound=s->codec?CD_WORD(s->codec->name):0;*refs=CD_SIGN(s->refs);*tag=s->codec_tag;
    return true;
}
bool ff_vive_cd_pixel_fields(uint64_t j,uint64_t *pix,uint64_t *bits,uint64_t *range,uint64_t *space,
                             uint64_t *prim,uint64_t *transfer,uint64_t *order,uint64_t *chroma)
{
    const AVCodecContext *s=CD_JOB(j)->codec;
    *pix=CD_SIGN(s->pix_fmt);*bits=CD_SIGN(s->bits_per_raw_sample);*range=s->color_range;*space=s->colorspace;
    *prim=s->color_primaries;*transfer=s->color_trc;*order=s->field_order;*chroma=s->chroma_sample_location;
    return true;
}
bool ff_vive_cd_pixel_name(uint64_t pix,uint64_t *name)
{ *name=CD_WORD(av_get_pix_fmt_name((enum AVPixelFormat)(int)pix));return true; }
bool ff_vive_cd_component_depth(uint64_t pix,uint64_t *found,uint64_t *depth)
{ const AVPixFmtDescriptor *p=av_pix_fmt_desc_get((enum AVPixelFormat)(int)pix);*found=!!p;*depth=p?CD_SIGN(p->comp[0].depth):0;return true; }
#define CD_LOOKUP(name, type, lookup) \
    bool ff_vive_cd_##name(uint64_t n,uint64_t *label) { *label=CD_WORD(lookup((type)(int)n));return true; }
CD_LOOKUP(range, enum AVColorRange, av_color_range_name)
CD_LOOKUP(space, enum AVColorSpace, av_color_space_name)
CD_LOOKUP(primaries, enum AVColorPrimaries, av_color_primaries_name)
CD_LOOKUP(transfer, enum AVColorTransferCharacteristic, av_color_transfer_name)
CD_LOOKUP(chroma, enum AVChromaLocation, av_chroma_location_name)
CD_LOOKUP(sample_name, enum AVSampleFormat, av_get_sample_fmt_name)
#undef CD_LOOKUP
bool ff_vive_cd_dimensions(uint64_t j,uint64_t *w,uint64_t *h,uint64_t *cw,uint64_t *ch,uint64_t *num,uint64_t *den)
{
    const AVCodecContext *s=CD_JOB(j)->codec;*w=CD_SIGN(s->width);*h=CD_SIGN(s->height);
    *cw=CD_SIGN(s->coded_width);*ch=CD_SIGN(s->coded_height);*num=CD_SIGN(s->sample_aspect_ratio.num);
    *den=CD_SIGN(s->sample_aspect_ratio.den);return true;
}
bool ff_vive_cd_reduce(uint64_t n,uint64_t d,uint64_t limit,uint64_t *num,uint64_t *den)
{ int a,b;av_reduce(&a,&b,(int64_t)n,(int64_t)d,(int64_t)limit);*num=CD_SIGN(a);*den=CD_SIGN(b);return true; }
bool ff_vive_cd_clock(uint64_t j,uint64_t *num,uint64_t *den)
{ AVRational q=CD_JOB(j)->codec->time_base;*num=CD_SIGN(q.num);*den=CD_SIGN(q.den);return true; }
bool ff_vive_cd_gcd(uint64_t n,uint64_t d,uint64_t *g)
{ *g=CD_SIGN((int)av_gcd((int64_t)n,(int64_t)d));return true; }
bool ff_vive_cd_video_options(uint64_t j,uint64_t *qmin,uint64_t *qmax,uint64_t *props)
{
    const AVCodecContext *s=CD_JOB(j)->codec;*qmin=CD_SIGN(s->qmin);*qmax=CD_SIGN(s->qmax);
#if FF_API_CODEC_PROPS
FF_DISABLE_DEPRECATION_WARNINGS
    *props=s->properties;
FF_ENABLE_DEPRECATION_WARNINGS
#else
    *props=0;
#endif
    return true;
}
bool ff_vive_cd_audio(uint64_t j,uint64_t *hz,uint64_t *sample,uint64_t *bits,uint64_t *initial,uint64_t *trailing)
{
    const AVCodecContext *s=CD_JOB(j)->codec;*hz=CD_SIGN(s->sample_rate);*sample=CD_SIGN(s->sample_fmt);
    *bits=CD_SIGN(s->bits_per_raw_sample);*initial=CD_SIGN(s->initial_padding);*trailing=CD_SIGN(s->trailing_padding);return true;
}
bool ff_vive_cd_layout(uint64_t j)
{ CdOutput *o=CD_JOB(j);av_channel_layout_describe_bprint(&o->codec->ch_layout,&o->print);return true; }
bool ff_vive_cd_sample_width(uint64_t fmt,uint64_t *bytes)
{ *bytes=CD_SIGN(av_get_bytes_per_sample((enum AVSampleFormat)(int)fmt));return true; }
bool ff_vive_cd_flags(uint64_t j,uint64_t *flags) { *flags=CD_SIGN(CD_JOB(j)->codec->flags);return true; }
bool ff_vive_cd_rates(uint64_t j,uint64_t *rate,uint64_t *max)
{ AVCodecContext *s=CD_JOB(j)->codec;*rate=CD_SIGN(get_bit_rate(s));*max=CD_SIGN(s->rc_max_rate);return true; }
