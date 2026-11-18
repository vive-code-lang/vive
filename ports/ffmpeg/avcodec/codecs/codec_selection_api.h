/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codec_selection.h>
#define CSET_WORD(p) ((uint64_t)(uintptr_t)(p))
#define CSET_PTR(T,p) ((T *)(uintptr_t)(p))
#define CSET_CALL(name, ...) av_assert0(vive_cset_##name(__VA_ARGS__))

static AVOnce cset_once = AV_ONCE_INIT;
#if HAVE_THREADS
static _Thread_local unsigned cset_inside;
#else
static unsigned cset_inside;
#endif
static void cset_boot(void)
{
    uint64_t done;
    CSET_CALL(initialize,&done);
}
bool ff_vive_cset_capacity(uint64_t *n) { *n=FF_ARRAY_ELEMS(codec_list);return true; }
bool ff_vive_cset_at(uint64_t i,uint64_t *codec) { *codec=CSET_WORD(codec_list[i]);return true; }
bool ff_vive_cset_inside(uint64_t *active) { *active=cset_inside;return true; }
bool ff_vive_cset_mark(uint64_t active) { cset_inside=(unsigned)active;return true; }
bool ff_vive_cset_once(void) { ff_thread_once(&cset_once,cset_boot);return true; }
bool ff_vive_cset_callback(uint64_t address,uint64_t *present,uint64_t *media)
{
    const FFCodec *c=CSET_PTR(const FFCodec,address);
    *present=!!c->get_supported_config;*media=(uint64_t)(int64_t)c->p.type;return true;
}
FF_DISABLE_DEPRECATION_WARNINGS
bool ff_vive_cset_pixels(uint64_t address,uint64_t *table)
{ *table=CSET_WORD(CSET_PTR(const FFCodec,address)->p.pix_fmts);return true; }
bool ff_vive_cset_fill(uint64_t address,uint64_t kind)
{
    const FFCodec *c=CSET_PTR(const FFCodec,address);
    const void **field;
    int count;
    switch((enum AVCodecConfig)kind) {
    case AV_CODEC_CONFIG_PIX_FORMAT: field=(const void **)&c->p.pix_fmts;break;
    case AV_CODEC_CONFIG_SAMPLE_FORMAT: field=(const void **)&c->p.sample_fmts;break;
    case AV_CODEC_CONFIG_SAMPLE_RATE: field=(const void **)&c->p.supported_samplerates;break;
    default: field=(const void **)&c->p.ch_layouts;break;
    }
    c->get_supported_config(NULL,&c->p,(enum AVCodecConfig)kind,0,field,&count);
    return true;
}
FF_ENABLE_DEPRECATION_WARNINGS
bool ff_vive_cset_cursor(uint64_t slot,uint64_t *row) { *row=CSET_WORD(*CSET_PTR(void *,slot));return true; }
bool ff_vive_cset_advance(uint64_t slot,uint64_t row) { *CSET_PTR(void *,slot)=CSET_PTR(void,row);return true; }
bool ff_vive_cset_public(uint64_t codec,uint64_t *address) { *address=CSET_WORD(&CSET_PTR(const FFCodec,codec)->p);return true; }
bool ff_vive_cset_attributes(uint64_t codec,uint64_t *id,uint64_t *decoder,uint64_t *experimental)
{
    const FFCodec *c=CSET_PTR(const FFCodec,codec);
    *id=(uint32_t)c->p.id;*decoder=c->is_decoder;*experimental=!!(c->p.capabilities & AV_CODEC_CAP_EXPERIMENTAL);
    return true;
}
bool ff_vive_cset_names_equal(uint64_t codec,uint64_t key,uint64_t bytes,uint64_t *match)
{
    const char *name=CSET_PTR(const FFCodec,codec)->p.name;
    return vive_cset_equal((const uint8_t *)name,strlen(name),CSET_PTR(const uint8_t,key),bytes,match);
}
bool ff_vive_cset_descriptor(uint64_t id,uint64_t *descriptor)
{ *descriptor=CSET_WORD(avcodec_descriptor_get((enum AVCodecID)id));return true; }
bool ff_vive_cset_check(uint64_t desc)
{ av_assert1(!desc || !(CSET_PTR(const AVCodecDescriptor,desc)->props & AV_CODEC_PROP_ENHANCEMENT));return true; }

const AVCodec *av_codec_iterate(void **opaque)
{ uint64_t result;CSET_CALL(next,CSET_WORD(opaque),&result);return CSET_PTR(const AVCodec,result); }
static const AVCodec *cset_find(uint64_t key,size_t size,int name,int decoder)
{ uint64_t result;CSET_CALL(find,key,size,name,decoder,&result);return CSET_PTR(const AVCodec,result); }
const AVCodec *avcodec_find_encoder(enum AVCodecID id) { return cset_find((uint32_t)id,0,0,0); }
const AVCodec *avcodec_find_decoder(enum AVCodecID id) { return cset_find((uint32_t)id,0,0,1); }
const AVCodec *avcodec_find_encoder_by_name(const char *name)
{ return cset_find(CSET_WORD(name),name?strlen(name):0,1,0); }
const AVCodec *avcodec_find_decoder_by_name(const char *name)
{ return cset_find(CSET_WORD(name),name?strlen(name):0,1,1); }
