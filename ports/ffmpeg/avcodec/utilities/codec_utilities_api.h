/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codec_utilities.h>
#define CU_WORD(p) ((uint64_t)(uintptr_t)(p))
#define CU_SIGN(n) ((uint64_t)(int64_t)(n))
#define CU_PTR(T, p) ((T *)(uintptr_t)(p))
#define CU_CALL(name, ...) av_assert0(vive_cu_##name(__VA_ARGS__))

bool ff_vive_cu_limits(uint64_t *padding, uint64_t *max)
{ *padding=AV_INPUT_BUFFER_PADDING_SIZE; *max=SIZE_MAX; return true; }
bool ff_vive_cu_max(uint64_t *max) { *max=SIZE_MAX; return true; }
bool ff_vive_cu_free_slot(uint64_t holder) { av_freep(CU_PTR(void,holder)); return true; }
bool ff_vive_cu_zero_size(uint64_t slot) { *CU_PTR(unsigned,slot)=0; return true; }
bool ff_vive_cu_fast_malloc(uint64_t holder, uint64_t current, uint64_t needed, uint64_t clear, uint64_t *out)
{
    void *p;
    if(clear) av_fast_mallocz(CU_PTR(void,holder),CU_PTR(unsigned,current),needed);
    else av_fast_malloc(CU_PTR(void,holder),CU_PTR(unsigned,current),needed);
    memcpy(&p,CU_PTR(void,holder),sizeof(p));
    *out=CU_WORD(p); return true;
}
bool ff_vive_cu_zero_memory(uint64_t ptr,uint64_t size)
{ uint64_t result; return vive_cu_zero(CU_PTR(uint8_t,ptr),size,&result); }
bool ff_vive_cu_is_decoder(uint64_t object,uint64_t *yes)
{ *yes=ffcodec(CU_PTR(const AVCodec,object))->is_decoder; return true; }
bool ff_vive_cu_literal(uint64_t none,uint64_t *text)
{ *text=CU_WORD(none?"none":"unknown_codec"); return true; }
bool ff_vive_cu_descriptor(uint64_t id,uint64_t *out)
{ *out=CU_WORD(avcodec_descriptor_get((enum AVCodecID)id)); return true; }
bool ff_vive_cu_descriptor_name(uint64_t desc,uint64_t *text)
{ *text=CU_WORD(CU_PTR(const AVCodecDescriptor,desc)->name); return true; }
bool ff_vive_cu_warn_id(uint64_t id)
{ av_log(NULL,AV_LOG_WARNING,"Codec 0x%x is not in the full list.\n",(unsigned)id); return true; }
bool ff_vive_cu_decoder(uint64_t id,uint64_t *out)
{ *out=CU_WORD(avcodec_find_decoder((enum AVCodecID)id)); return true; }
bool ff_vive_cu_encoder(uint64_t id,uint64_t *out)
{ *out=CU_WORD(avcodec_find_encoder((enum AVCodecID)id)); return true; }
bool ff_vive_cu_codec_name(uint64_t codec,uint64_t *text)
{ *text=CU_WORD(CU_PTR(const AVCodec,codec)->name); return true; }
bool ff_vive_cu_profiles(uint64_t owner,uint64_t descriptor,uint64_t *list)
{
    *list=CU_WORD(descriptor ? CU_PTR(const AVCodecDescriptor,owner)->profiles : CU_PTR(const AVCodec,owner)->profiles);
    return true;
}
bool ff_vive_cu_profile_at(uint64_t table,uint64_t i,uint64_t *value,uint64_t *name)
{ const AVProfile *p=&CU_PTR(const AVProfile,table)[i]; *value=CU_SIGN(p->profile); *name=CU_WORD(p->name); return true; }
bool ff_vive_cu_hw_table(uint64_t codec,uint64_t *out)
{ *out=CU_WORD(ffcodec(CU_PTR(const AVCodec,codec))->hw_configs); return true; }
bool ff_vive_cu_hw_at(uint64_t table,uint64_t i,uint64_t *config)
{
    const AVCodecHWConfigInternal *const *list=(const AVCodecHWConfigInternal *const *)(uintptr_t)table;
    *config=list[i] ? CU_WORD(&list[i]->public) : 0;
    return true;
}
bool ff_vive_cu_cpb_new(uint64_t *object,uint64_t *size)
{ *size=sizeof(AVCPBProperties); *object=CU_WORD(av_mallocz(sizeof(AVCPBProperties))); return true; }
bool ff_vive_cu_store_size(uint64_t slot,uint64_t size) { *CU_PTR(size_t,slot)=size; return true; }
bool ff_vive_cu_cpb_delay(uint64_t raw,uint64_t delay) { CU_PTR(AVCPBProperties,raw)->vbv_delay=delay; return true; }
bool ff_vive_cu_matrix(uint64_t f,uint64_t *found,uint64_t *data,uint64_t *n,uint64_t *size)
{
    AVFrameSideData *sd=av_frame_get_side_data(CU_PTR(AVFrame,f),AV_FRAME_DATA_MATRIXENCODING);
    *found=CU_WORD(sd); *data=sd?CU_WORD(sd->data):0; *n=sd?sd->size:0; *size=sizeof(enum AVMatrixEncoding);
    return true;
}
bool ff_vive_cu_matrix_new(uint64_t f,uint64_t width,uint64_t *data)
{
    AVFrameSideData *sd=av_frame_new_side_data(CU_PTR(AVFrame,f),AV_FRAME_DATA_MATRIXENCODING,width);
    *data=sd?CU_WORD(sd->data):0;return true;
}
bool ff_vive_cu_matrix_write(uint64_t ptr,uint64_t n,uint64_t width,uint64_t value)
{ uint64_t result; return vive_cu_native_store(CU_PTR(uint8_t,ptr),n,value,width,HAVE_BIGENDIAN,&result); }
bool ff_vive_cu_error(uint64_t invalid,uint64_t *status)
{ *status=CU_SIGN(invalid?AVERROR_INVALIDDATA:AVERROR(ENOMEM)); return true; }
bool ff_vive_cu_time_input(uint64_t frame,uint64_t *found,uint64_t *data,uint64_t *length)
{
    AVFrameSideData *sd=av_frame_get_side_data(CU_PTR(const AVFrame,frame),AV_FRAME_DATA_S12M_TIMECODE);
    *found=CU_WORD(sd); *data=sd?CU_WORD(sd->data):0; *length=sd?sd->size:0; return true;
}
bool ff_vive_cu_time_head(uint64_t data,uint64_t n,uint64_t *out)
{ return vive_cu_native_load(CU_PTR(const uint8_t,data),n,0,sizeof(uint32_t),HAVE_BIGENDIAN,out); }
bool ff_vive_cu_save_data(uint64_t output,uint64_t data) { *CU_PTR(void *,output)=CU_PTR(void,data);return true; }
bool ff_vive_cu_alloc_output(uint64_t size,uint64_t *out) { *out=CU_WORD(av_mallocz(size));return true; }
bool ff_vive_cu_encode_time(uint64_t data,uint64_t n,uint64_t out,uint64_t clocks,uint64_t num,uint64_t den)
{
    uint64_t result;
    return vive_cu_clock_bits(CU_PTR(const uint8_t,data),n,CU_PTR(uint8_t,out),4*sizeof(uint32_t),
                              clocks,num,den,HAVE_BIGENDIAN,&result);
}
bool ff_vive_cu_time_fields(uint64_t num,uint64_t den,uint64_t raw,uint64_t *drop,uint64_t *hours,
                            uint64_t *minutes,uint64_t *seconds,uint64_t *frames)
{
    unsigned d,h,m,s,f;
    ff_timecode_set_smpte(&d,&h,&m,&s,&f,(AVRational){(int)num,(int)den},(uint32_t)raw,0,0);
    *drop=d; *hours=h; *minutes=m; *seconds=s; *frames=f; return true;
}

static void cu_padded(void *ptr,unsigned *size,size_t min,int zero)
{ uint64_t result; CU_CALL(padded,CU_WORD(ptr),CU_WORD(size),min,zero,&result); }
static int cu_kind(const AVCodec *codec,int decode)
{ uint64_t yes; CU_CALL(classification,CU_WORD(codec),decode,&yes); return (int)yes; }
static int cu_capability(const AVCodec *codec)
{ uint64_t yes; CU_CALL(capability,ffcodec(codec)->caps_internal,FF_CODEC_CAP_SKIP_FRAME_FILL_PARAM,&yes);return (int)yes; }
static const char *cu_name(enum AVCodecID id)
{ uint64_t name;CU_CALL(name,(unsigned)id,AV_CODEC_ID_NONE,&name);return CU_PTR(const char,name); }
static const char *cu_profile(uint64_t owner,int descriptor,int profile)
{ uint64_t name;CU_CALL(profile,owner,descriptor,CU_SIGN(profile),CU_SIGN(AV_PROFILE_UNKNOWN),&name);return CU_PTR(const char,name); }
static const AVCodecHWConfig *cu_hw(const AVCodec *codec,int index)
{ uint64_t config;CU_CALL(hw_config,CU_WORD(codec),CU_SIGN(index),&config);return CU_PTR(const AVCodecHWConfig,config); }
static AVCPBProperties *cu_cpb(size_t *size)
{ uint64_t ptr;CU_CALL(cpb,CU_WORD(size),&ptr);return CU_PTR(AVCPBProperties,ptr); }
static int cu_matrix(AVFrame *f,enum AVMatrixEncoding encoding)
{ uint64_t status;CU_CALL(matrix,CU_WORD(f),(unsigned)encoding,&status);return (int)status; }
static int cu_sei(const AVFrame *f,AVRational rate,size_t prefix,void **data,size_t *size)
{ uint64_t status;CU_CALL(time_sei,CU_WORD(f),CU_SIGN(rate.num),CU_SIGN(rate.den),prefix,CU_WORD(data),CU_WORD(size),&status);return (int)status; }
static unsigned cu_xiph(uint8_t *out,unsigned value)
{ uint64_t length;CU_CALL(xiph,out,(size_t)value/255+1,value,&length);return (unsigned)length; }
static int cu_pair(const uint16_t (*table)[2],int count,int left,int right)
{
    uint64_t found;
    CU_CALL(pair,(const uint8_t *)table,count>0?(size_t)count*sizeof(*table):0,CU_SIGN(count),
            CU_SIGN(left),CU_SIGN(right),HAVE_BIGENDIAN,&found);
    return (int)found;
}
