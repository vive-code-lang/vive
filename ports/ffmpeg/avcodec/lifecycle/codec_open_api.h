/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codec_lifecycle.h>
#include <codec_lifecycle_registry.h>
#define CO_PTR(T, p) ((T *)(uintptr_t)(p))
#define CO_CTX(p) CO_PTR(AVCodecContext, p)
#define CO_STATE(p) CO_PTR(AVCodecInternal, p)
#define CO_CODEC(p) CO_PTR(const AVCodec, p)
#define CO_WORD(p) ((uint64_t)(uintptr_t)(p))
#define CO_INT(i) ((uint64_t)(int64_t)(i))
#define CO_CALL(name, ...) av_assert0(vive_copen_##name(__VA_ARGS__))

bool ff_vive_co_binding(uint64_t ctx, uint64_t *codec, uint64_t *kind, uint64_t *id)
{ AVCodecContext *s=CO_CTX(ctx); *codec=CO_WORD(s->codec); *kind=CO_INT(s->codec_type); *id=s->codec_id; return true; }
bool ff_vive_co_identity(uint64_t raw, uint64_t *kind, uint64_t *id, uint64_t *decoder)
{ const AVCodec *c=CO_CODEC(raw); *kind=CO_INT(c->type); *id=c->id; *decoder=ff_codec_is_decoder(c); return true; }
bool ff_vive_co_bind(uint64_t raw, uint64_t codec)
{ AVCodecContext *s=CO_CTX(raw); const AVCodec *c=CO_CODEC(codec); s->codec=c; s->codec_type=c->type; s->codec_id=c->id; return true; }
bool ff_vive_co_live(uint64_t ctx, uint64_t *yes) { *yes=avcodec_is_open(CO_CTX(ctx)); return true; }
bool ff_vive_co_extra(uint64_t ctx, uint64_t *n, uint64_t *limit)
{ *n=CO_INT(CO_CTX(ctx)->extradata_size); *limit=FF_MAX_EXTRADATA_SIZE; return true; }
bool ff_vive_co_errors(uint64_t *invalid,uint64_t *nomem,uint64_t *experimental)
{ *invalid=CO_INT(AVERROR(EINVAL)); *nomem=CO_INT(AVERROR(ENOMEM)); *experimental=CO_INT(AVERROR_EXPERIMENTAL); return true; }
bool ff_vive_co_list_entry(uint64_t holder, uint64_t *entry)
{ *entry=CO_WORD(av_dict_get(*CO_PTR(AVDictionary *,holder),"codec_whitelist",NULL,0)); return true; }
bool ff_vive_co_set_list(uint64_t ctx,uint64_t entry,uint64_t *rc)
{ const AVDictionaryEntry *e=CO_PTR(const AVDictionaryEntry,entry); *rc=CO_INT(av_opt_set(CO_CTX(ctx),e->key,e->value,0)); return true; }
bool ff_vive_co_whitelist(uint64_t ctx,uint64_t *out) { *out=CO_WORD(CO_CTX(ctx)->codec_whitelist); return true; }
bool ff_vive_co_matches(uint64_t codec,uint64_t list,uint64_t *yes)
{ *yes=av_match_list(CO_CODEC(codec)->name,CO_PTR(const char,list),',')>0;return true; }
bool ff_vive_co_new_state(uint64_t ctx,uint64_t decoder,uint64_t *state)
{
    AVCodecInternal *s=decoder ? ff_decode_internal_alloc() : ff_encode_internal_alloc();
    CO_CTX(ctx)->internal=s;
    *state=CO_WORD(s);
    return true;
}
bool ff_vive_co_new_frame(uint64_t state,uint64_t *live)
{ AVCodecInternal *s=CO_STATE(state);s->buffer_frame=av_frame_alloc();*live=!!s->buffer_frame;return true; }
bool ff_vive_co_new_packet(uint64_t state,uint64_t *live)
{ AVCodecInternal *s=CO_STATE(state);s->buffer_pkt=av_packet_alloc();*live=!!s->buffer_pkt;return true; }
bool ff_vive_co_private_info(uint64_t ctx,uint64_t codec,uint64_t *size,uint64_t *data,uint64_t *cls)
{ const AVCodec *c=CO_CODEC(codec);*size=CO_INT(ffcodec(c)->priv_data_size);*data=CO_WORD(CO_CTX(ctx)->priv_data);*cls=CO_WORD(c->priv_class);return true; }
bool ff_vive_co_discard_binding(uint64_t ctx) { CO_CTX(ctx)->priv_data=NULL;return true; }
bool ff_vive_co_private_new(uint64_t ctx,uint64_t size,uint64_t *data)
{ void *p=av_mallocz((size_t)size);CO_CTX(ctx)->priv_data=p;*data=CO_WORD(p);return true; }
bool ff_vive_co_private_defaults(uint64_t p,uint64_t cls)
{ *CO_PTR(const AVClass *,p)=CO_PTR(const AVClass,cls);av_opt_set_defaults(CO_PTR(void,p));return true; }
bool ff_vive_co_options(uint64_t ctx,uint64_t options,uint64_t *rc)
{ *rc=CO_INT(av_opt_set_dict2(CO_CTX(ctx),CO_PTR(AVDictionary *,options),AV_OPT_SEARCH_CHILDREN));return true; }
bool ff_vive_co_dimensions(uint64_t ctx,uint64_t *cw,uint64_t *ch,uint64_t *w,uint64_t *h)
{ const AVCodecContext *s=CO_CTX(ctx);*cw=CO_INT(s->coded_width);*ch=CO_INT(s->coded_height);*w=CO_INT(s->width);*h=CO_INT(s->height);return true; }
bool ff_vive_co_preserve_coded(uint64_t codec,uint64_t *yes)
{ *yes=co_keep_dimensions(CO_CODEC(codec)->id);return true; }
bool ff_vive_co_set_dimensions(uint64_t ctx,uint64_t w,uint64_t h,uint64_t *rc)
{ *rc=CO_INT(ff_set_dimensions(CO_CTX(ctx),(int)w,(int)h));return true; }
bool ff_vive_co_check_image(uint64_t ctx,uint64_t w,uint64_t h,uint64_t *rc)
{ AVCodecContext *s=CO_CTX(ctx);*rc=CO_INT(av_image_check_size2((unsigned)w,(unsigned)h,s->max_pixels,AV_PIX_FMT_NONE,0,s));return true; }
bool ff_vive_co_check_aspect(uint64_t ctx,uint64_t *rc)
{ AVCodecContext *s=CO_CTX(ctx);*rc=CO_INT(av_image_check_sar(s->width,s->height,s->sample_aspect_ratio));return true; }
bool ff_vive_co_reset_aspect(uint64_t ctx,uint64_t num,uint64_t den)
{ CO_CTX(ctx)->sample_aspect_ratio=(AVRational){(int)num,(int)den};return true; }
bool ff_vive_co_audio(uint64_t ctx,uint64_t codec,uint64_t *rate,uint64_t *align,uint64_t *channels,uint64_t *conf)
{ AVCodecContext *s=CO_CTX(ctx);*rate=CO_INT(s->sample_rate);*align=CO_INT(s->block_align);*channels=CO_INT(s->ch_layout.nb_channels);*conf=!!(CO_CODEC(codec)->capabilities&AV_CODEC_CAP_CHANNEL_CONF);return true; }
bool ff_vive_co_layout(uint64_t ctx,uint64_t *ok) { *ok=av_channel_layout_check(&CO_CTX(ctx)->ch_layout);return true; }
bool ff_vive_co_channel_limit(uint64_t *max) { *max=FF_SANE_NB_CHANNELS;return true; }
bool ff_vive_co_descriptor(uint64_t ctx)
{ AVCodecContext *s=CO_CTX(ctx);s->frame_num=0;s->codec_descriptor=avcodec_descriptor_get(s->codec_id);return true; }
bool ff_vive_co_experimental(uint64_t ctx,uint64_t codec,uint64_t *restricted,uint64_t *strict,uint64_t *minimum)
{ *restricted=!!(CO_CODEC(codec)->capabilities&AV_CODEC_CAP_EXPERIMENTAL);*strict=CO_INT(CO_CTX(ctx)->strict_std_compliance);*minimum=CO_INT(FF_COMPLIANCE_EXPERIMENTAL);return true; }
bool ff_vive_co_alternative(uint64_t codec,uint64_t decoder,uint64_t *alt)
{ enum AVCodecID id=CO_CODEC(codec)->id;*alt=CO_WORD(decoder ? avcodec_find_decoder(id) : avcodec_find_encoder(id));return true; }
bool ff_vive_co_is_experimental(uint64_t codec,uint64_t *yes)
{ *yes=!!(CO_CODEC(codec)->capabilities & AV_CODEC_CAP_EXPERIMENTAL);return true; }
bool ff_vive_co_clock(uint64_t ctx,uint64_t *num,uint64_t *den)
{ AVRational q=CO_CTX(ctx)->time_base;*num=CO_INT(q.num);*den=CO_INT(q.den);return true; }
bool ff_vive_co_set_clock(uint64_t ctx,uint64_t num,uint64_t den)
{ CO_CTX(ctx)->time_base=(AVRational){(int)num,(int)den};return true; }
bool ff_vive_co_preinit_encoder(uint64_t ctx,uint64_t *rc) { *rc=CO_INT(ff_encode_preinit(CO_CTX(ctx)));return true; }
bool ff_vive_co_preinit_decoder(uint64_t ctx,uint64_t *rc) { *rc=CO_INT(ff_decode_preinit(CO_CTX(ctx)));return true; }
bool ff_vive_co_threads(uint64_t *yes) { *yes=HAVE_THREADS;return true; }
bool ff_vive_co_pool(uint64_t state,uint64_t *pool) { *pool=CO_WORD(CO_STATE(state)->frame_thread_encoder);return true; }
bool ff_vive_co_has_init(uint64_t codec,uint64_t *present) { *present=!!ffcodec(CO_CODEC(codec))->init;return true; }
bool ff_vive_co_serial(uint64_t codec,uint64_t *yes)
{ *yes=!!(ffcodec(CO_CODEC(codec))->caps_internal & FF_CODEC_CAP_NOT_INIT_THREADSAFE);return true; }
bool ff_vive_co_lock(void) { ff_mutex_lock(&codec_mutex);return true; }
bool ff_vive_co_unlock(void) { ff_mutex_unlock(&codec_mutex);return true; }
bool ff_vive_co_threads_init(uint64_t ctx,uint64_t *rc)
{ *rc=HAVE_THREADS ? CO_INT(ff_thread_init(CO_CTX(ctx))) : 0;return true; }
bool ff_vive_co_auto(uint64_t codec,uint64_t *yes)
{ *yes=!!(ffcodec(CO_CODEC(codec))->caps_internal & FF_CODEC_CAP_AUTO_THREADS);return true; }
bool ff_vive_co_set_threads(uint64_t ctx,uint64_t n) { CO_CTX(ctx)->thread_count=(int)n;return true; }
bool ff_vive_co_frame(uint64_t ctx,uint64_t *yes) { *yes=!!(CO_CTX(ctx)->active_thread_type & FF_THREAD_FRAME);return true; }
bool ff_vive_co_init(uint64_t ctx,uint64_t codec,uint64_t *rc)
{ *rc=CO_INT(ffcodec(CO_CODEC(codec))->init(CO_CTX(ctx)));return true; }
bool ff_vive_co_cleanup(uint64_t codec,uint64_t *flag)
{ *flag=ffcodec(CO_CODEC(codec))->caps_internal & FF_CODEC_CAP_INIT_CLEANUP;return true; }
bool ff_vive_co_close_flag(uint64_t state,uint64_t flag) { CO_STATE(state)->needs_close=(int)flag;return true; }
bool ff_vive_co_width(uint64_t id,uint64_t *bits) { *bits=av_get_bits_per_sample((enum AVCodecID)id);return true; }
bool ff_vive_co_rate_fields(uint64_t ctx,uint64_t *kind,uint64_t *rate,uint64_t *freq,uint64_t *channels,uint64_t *id)
{ AVCodecContext *s=CO_CTX(ctx);*kind=CO_INT(s->codec_type);*rate=CO_INT(s->bit_rate);*freq=CO_INT(s->sample_rate);*channels=CO_INT(s->ch_layout.nb_channels);*id=s->codec_id;return true; }
bool ff_vive_co_set_rate(uint64_t ctx,uint64_t value) { CO_CTX(ctx)->bit_rate=(int64_t)value;return true; }
bool ff_vive_co_delay(uint64_t ctx,uint64_t state) { CO_STATE(state)->skip_samples=CO_CTX(ctx)->delay;return true; }
bool ff_vive_co_coded_bits(uint64_t ctx,uint64_t *n) { *n=CO_INT(CO_CTX(ctx)->bits_per_coded_sample);return true; }
bool ff_vive_co_check_private(uint64_t ctx,uint64_t codec)
{ av_assert0(*(const AVClass **)CO_CTX(ctx)->priv_data==CO_CODEC(codec)->priv_class);return true; }
bool ff_vive_co_close(uint64_t ctx) { ff_codec_close(CO_CTX(ctx));return true; }

bool ff_vive_co_report(uint64_t ctx,uint64_t codec,uint64_t diagnostic)
{
    AVCodecContext *s=CO_CTX(ctx);
    const AVCodec *c=CO_CODEC(codec);
    switch (diagnostic) {
    case 0: av_log(s, AV_LOG_ERROR, CO_NO_CODEC "\n"); break;
    case 1: av_log(s, AV_LOG_ERROR, CO_WRONG_CODEC "\n",s->codec->name,c->name); break;
    case 2: av_log(s, AV_LOG_ERROR, CO_MISMATCH "\n"); break;
    case 3: av_log(s, AV_LOG_ERROR, CO_WHITELIST "\n",c->name,s->codec_whitelist); break;
    case 4: av_log(s, AV_LOG_WARNING, CO_DIMENSIONS "\n"); break;
    case 5: av_log(s, AV_LOG_WARNING, CO_ASPECT "\n",s->sample_aspect_ratio.num,s->sample_aspect_ratio.den); break;
    case 6: av_log(s, AV_LOG_ERROR, CO_RATE "\n",s->sample_rate); break;
    case 7: av_log(s, AV_LOG_ERROR, CO_ALIGNMENT "\n",s->block_align); break;
    case 8: av_log(s, AV_LOG_ERROR, CO_CHANNELS_REQUIRED "\n",ff_codec_is_decoder(c)?"Decoder":"Encoder"); break;
    case 9: av_log(s, AV_LOG_ERROR, CO_LAYOUT "\n"); break;
    case 10: av_log(s, AV_LOG_ERROR, CO_CHANNELS_LIMIT "\n",s->ch_layout.nb_channels); break;
    case 11: av_log(s, AV_LOG_ERROR, CO_EXPERIMENTAL "\n",ff_codec_is_encoder(c)?"encoder":"decoder",c->name,FF_COMPLIANCE_EXPERIMENTAL); break;
    }
    return true;
}
bool ff_vive_co_report_alternative(uint64_t ctx,uint64_t codec,uint64_t alt)
{
    const AVCodec *c=CO_CODEC(codec);
    av_log(CO_CTX(ctx),AV_LOG_ERROR,CO_ALTERNATIVE "\n",ff_codec_is_encoder(c)?"encoder":"decoder",CO_CODEC(alt)->name);
    return true;
}

static int64_t get_bit_rate(AVCodecContext *ctx)
{ uint64_t result;CO_CALL(bitrate,CO_WORD(ctx),&result);return (int64_t)result; }

int attribute_align_arg avcodec_open2(AVCodecContext *ctx,const AVCodec *codec,AVDictionary **options)
{
    uint64_t status;
    CO_CALL(open,CO_WORD(ctx),CO_WORD(codec),CO_WORD(options),&status);
    return (int)status;
}
