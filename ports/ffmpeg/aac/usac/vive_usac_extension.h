/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveUsacExtension {
    AACDecContext *ac;
    AACUsacElemConfig *element;
    GetBitContext *outer, *current, local;
    uint8_t fixed[512];
    uint8_t *preroll;
} ViveUsacExtension;

static inline bool ff_vive_usac_ext_read(uint64_t job, uint64_t width, uint64_t *value)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    *value=get_bits_long(s->current,width);
    return true;
}

static inline bool ff_vive_usac_ext_skip(uint64_t job, uint64_t count)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    skip_bits_long(s->current,(int)count);
    return true;
}

static inline bool ff_vive_usac_ext_layout(uint64_t job, uint64_t *length, uint64_t *fragmented, uint64_t *offset, uint64_t *kind)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    AACUsacElemConfig *e=s->element;
    *length=e->ext.default_len;*fragmented=e->ext.payload_frag;*offset=e->ext.pl_data_offset;*kind=e->ext.type;
    return true;
}

static inline bool ff_vive_usac_ext_count(uint64_t job, uint64_t offset)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    AACUsacElemConfig *e=s->element;
    e->ext.pl_data_offset=offset;
    return true;
}

static inline bool ff_vive_usac_ext_allocate(uint64_t job, uint64_t old, uint64_t count, uint64_t *reason)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    AACUsacElemConfig *e=s->element;
    uint8_t *p=av_refstruct_alloc_ext(old+count,AV_REFSTRUCT_FLAG_NO_ZEROING,NULL,NULL);
    if (!p) { *reason=AVERROR(ENOMEM);return false; }
    if (e->ext.pl_buf) memcpy(p,e->ext.pl_buf,old);
    av_refstruct_unref(&e->ext.pl_buf);e->ext.pl_buf=p;
    return true;
}

static inline bool ff_vive_usac_ext_byte(uint64_t job, uint64_t i, uint64_t byte)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    AACUsacElemConfig *e=s->element;
    e->ext.pl_buf[i]=byte;
    return true;
}

static inline bool ff_vive_usac_ext_reader(uint64_t job, uint64_t count, uint64_t *reason)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    AACUsacElemConfig *e=s->element;
    int ret=init_get_bits8(&s->local,e->ext.pl_buf,count);
    if (ret<0) return usac_cfg_result(ret,reason);
    s->current=&s->local;
    return true;
}

static inline bool ff_vive_usac_ext_position(uint64_t job, uint64_t *position)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    *position=get_bits_count(s->outer);
    return true;
}

static inline bool ff_vive_usac_ext_release(uint64_t job)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    AACUsacElemConfig *e=s->element;
    av_refstruct_unref(&e->ext.pl_buf);s->current=s->outer;
    return true;
}

static inline bool ff_vive_usac_ext_reconfigure(uint64_t job, uint64_t *changed, uint64_t *reason)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    OutputConfiguration *oc=&s->ac->oc[1];
    MPEG4AudioConfig backup=oc->m4ac;GetBitContext gb=*s->current;
    int ret=ff_aac_usac_config_decode(s->ac,s->ac->avctx,&gb,oc,oc->m4ac.chan_config);
    if (ret<0) {oc->m4ac=backup;return usac_cfg_result(ret,reason);}
    oc->m4ac.chan_config=0;*changed=memcmp(&oc->m4ac,&backup,sizeof(backup))!=0;
    return true;
}

static inline bool ff_vive_usac_pre_reserve(uint64_t job, uint64_t count, uint64_t *reason)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    if (count*8>sizeof(s->fixed)) {
        uint8_t *p=av_realloc_array(s->preroll==s->fixed?NULL:s->preroll,count,8);
        if (!p) { *reason=AVERROR(ENOMEM);return false; }
        s->preroll=p;
    }
    return true;
}

static inline bool ff_vive_usac_pre_byte(uint64_t job, uint64_t i, uint64_t value)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    s->preroll[i]=value;
    return true;
}

static inline bool ff_vive_usac_pre_decode(uint64_t job, uint64_t count, uint64_t *stop)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    GetBitContext gb;int got=0;
    int ret=init_get_bits8(&gb,s->preroll,count);
    if (ret>=0) ret=ff_aac_usac_decode_frame(s->ac->avctx,s->ac,&gb,&got);
    *stop=ret<0;
    return true;
}

static inline bool ff_vive_usac_pre_free(uint64_t job)
{
    ViveUsacExtension *s=(ViveUsacExtension *)(uintptr_t)job;
    if (s->preroll!=s->fixed) av_free(s->preroll);
    s->preroll=s->fixed;
    return true;
}

#include "vive_usac_extension_local.h"
static int parse_ext_ele(AACDecContext *ac, AACUsacElemConfig *e, GetBitContext *gb)
{
    ViveUsacExtension s={.ac=ac,.element=e,.outer=gb,.current=gb};s.preroll=s.fixed;
    uint64_t ret;
    return vive_usac_extension((uintptr_t)&s,&ret) ? (int)ret : AVERROR_INVALIDDATA;
}
