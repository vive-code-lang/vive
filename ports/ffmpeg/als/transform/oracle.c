/* Included after the pinned alsdec.c so the comparison exercises its private
 * helpers in the same translation unit as the registered codec.
 * SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned word(void) { uint8_t d[4]; if(fread(d,1,4,stdin)!=4) exit(2); return AV_RB32(d); }
static void emit(uint32_t v) { uint8_t d[4]; AV_WB32(d,v); fwrite(d,1,4,stdout); }
static uint8_t *new_bits(GetBitContext *g)
{
    unsigned bits=word(), bytes=(bits+7)/8;
    uint8_t *input=av_mallocz(bytes+AV_INPUT_BUFFER_PADDING_SIZE);
    if(!input || fread(input,1,bytes,stdin)!=bytes || init_get_bits(g,input,bits)<0) exit(2);
    return input;
}
static uint32_t next_random(uint32_t *q) { return *q=*q*1664525u+1013904223u; }
static void logs(void *ctx, int level, const char *format, va_list list) {
    if(level<=AV_LOG_WARNING) vfprintf(stderr,format,list);
}

static int float_bits(void)
{
    uint32_t seed=783;
    for (unsigned i=0;i<100000;i++) {
        uint32_t raw=next_random(&seed), corr=next_random(&seed), acf=next_random(&seed)&0x7fffff, shift=next_random(&seed)&255;
        switch (i%7) {
        case 0: raw=1u<<(i%32); break;
        case 1: raw=0u-(1u<<(i%32)); break;
        case 2: raw=0; break;
        case 3: acf=0; break;
        case 4: acf=1; break;
        case 5: corr=(1u<<(i%32))-1; break;
        }
#if defined(CONFIG_LIBVIVE_ALS_TRANSFORM) && CONFIG_LIBVIVE_ALS_TRANSFORM
        uint64_t bits;
        if(!vive_als_float_bits(raw,corr,acf,shift,&bits)) return 2;
        emit(bits);
#else
        if(!raw) {emit(corr);continue;}
        float x = (float)(int32_t)raw * 0x1p-23f;
        uint32_t b=0x3f800000U|acf, bits;
        float scale;
        memcpy(&scale,&b,sizeof(scale));x *= scale;memcpy(&bits,&x,sizeof(bits));
        uint32_t m=((bits&0x7fffff)|0x800000)+corr, e=(bits>>23)&255;
        while(m>=0x1000000) {e++;m>>=1;}
        if(m)e+=shift-127;
        emit(((bits>>31)<<31)|(e<<23)|(m&0x7fffff));
#endif
    }
    return ferror(stdout);
}
static int mlz_cases(int reject)
{
    MLZ m={0}; GetBitContext g;
    if(reject) av_max_alloc(1);
    int rc=ff_mlz_init_dict(NULL,&m);
    if(reject) av_max_alloc(INT_MAX);
    emit(rc); if(rc<0)return 0;
    ff_mlz_flush_dict(&m);
    unsigned steps=word();
    for (unsigned i=0;i<steps;i++) {
        unsigned reset=word(), n=word(), corrupt=word();
        if(reset)ff_mlz_flush_dict(&m);
        if(corrupt) {
            m.next_code=262;
            m.dict[261]=(MLZDict){261,260,17,3};
            m.dict[260]=(MLZDict){260,65,31,2};
            if(corrupt==1)m.dict[261].match_len=n+2;
            if(corrupt==2)m.dict[261].parent_code=-1;
            if(corrupt==3)m.dict[260].parent_code=40000;
            if(corrupt==4)m.dict[260].match_len=65537;
        }
        uint8_t *input=new_bits(&g),*dst=av_malloc(n+8);
        memset(dst,0xa5,n+8);
        emit(ff_mlz_decompression(&m,&g,n,dst));emit(get_bits_count(&g));
        fwrite(dst,1,n+8,stdout);emit(m.dic_code_bit);emit(m.current_dic_index_max);emit(m.bump_code);emit(m.next_code);emit(m.freeze_flag);
        for(int k=FIRST_CODE;k<m.next_code;k++) {emit(m.dict[k].parent_code);emit(m.dict[k].char_code);emit(m.dict[k].match_len);}
        av_free(input);av_free(dst);
    }
    av_free(m.dict);return ferror(stdout);
}
static int transforms(int floating)
{
    unsigned channels=word(),n=word(),steps=word(),history=2,stride=n+history;
    ALSDecContext s={0}; ALSBlockData b={0}; MLZ m={0};
    s.avctx=avcodec_alloc_context3(NULL);
    s.avctx->ch_layout.nb_channels=channels;s.sconf.frame_length=n;s.sconf.max_order=history;
    s.cur_frame_length=n;s.ltp_lag_length=8;
    s.raw_buffer=av_calloc((size_t)channels*stride,4);
    s.raw_samples=av_calloc(channels,sizeof(*s.raw_samples));s.raw_mantissa=av_calloc(channels,sizeof(*s.raw_mantissa));
    s.chan_data_buffer=av_calloc((size_t)channels*channels,sizeof(ALSChannelData));s.chan_data=av_calloc(channels,sizeof(*s.chan_data));
    s.reverted_channels=av_calloc(channels,sizeof(int));s.const_block=av_calloc(channels,sizeof(int));
    s.shift_lsbs=s.opt_order=(unsigned *)s.const_block;s.store_prev_samples=s.use_ltp=s.ltp_lag=s.const_block;
    s.lpc_cof=s.quant_cof=s.ltp_gain=s.raw_samples;
    s.acf=av_calloc(channels,sizeof(*s.acf));s.last_acf_mantissa=av_calloc(channels,sizeof(int));s.shift_value=av_calloc(channels,sizeof(int));s.last_shift_value=av_calloc(channels,sizeof(int));
    s.nbits=av_calloc(n,4);s.larray=av_calloc(n,4);s.mlz=&m;
    if(ff_mlz_init_dict(NULL,&m)<0)return 2;
    ff_mlz_flush_dict(&m);
    for(unsigned ch=0;ch<channels;ch++) {
        s.raw_samples[ch]=s.raw_buffer+ch*stride+history;s.raw_mantissa[ch]=av_calloc(n,4);s.chan_data[ch]=s.chan_data_buffer+ch*channels;
    }
    for(unsigned step=0;step<steps;step++) {
        unsigned option=word();uint8_t *input;
        s.frame_id=step;
        for(unsigned ch=0;ch<channels;ch++) for(unsigned i=0;i<n;i++) s.raw_samples[ch][i]=word();
        int rc=0;
        if(floating) {
            input=new_bits(&s.gb); rc=read_diff_float_data(&s,option);
            emit(rc);emit(get_bits_count(&s.gb));av_free(input);
            for(unsigned ch=0;ch<channels;ch++) {
                emit(s.acf[ch].sign);emit(s.acf[ch].mant);emit(s.acf[ch].exp);
                emit(s.last_acf_mantissa[ch]);emit(s.shift_value[ch]);emit(s.last_shift_value[ch]);
                for(unsigned i=0;i<n;i++)emit(s.raw_mantissa[ch][i]);
            }
            for(unsigned i=0;i<n;i++)emit(s.nbits[i]);
        } else {
            for(unsigned ch=0;ch<channels;ch++) {
                input=new_bits(&s.gb);int ret=read_channel_data(&s,s.chan_data[ch],ch);
                emit(ret);emit(get_bits_count(&s.gb));av_free(input);if(ret<0)rc=ret;
            }
            fwrite(s.chan_data_buffer,sizeof(ALSChannelData),channels*channels,stdout);
            memset(s.reverted_channels,0,channels*sizeof(int));
            if(!rc) for(unsigned ch=0;ch<channels;ch++) {
                b.block_length=option;
                rc=revert_channel_correlation(&s,&b,s.chan_data,s.reverted_channels,0,ch);
                emit(rc);if(rc<0)break;
            }
            for(unsigned ch=0;ch<channels;ch++)emit(s.reverted_channels[ch]);
        }
        for(unsigned ch=0;ch<channels;ch++)for(unsigned i=0;i<n;i++)emit(s.raw_samples[ch][i]);
    }
    for(unsigned ch=0;ch<channels;ch++)av_free(s.raw_mantissa[ch]);
    av_free(s.raw_samples);av_free(s.raw_mantissa);av_free(s.raw_buffer);av_free(s.chan_data_buffer);av_free(s.chan_data);
    av_free(s.reverted_channels);av_free(s.const_block);av_free(s.acf);av_free(s.last_acf_mantissa);av_free(s.shift_value);
    av_free(s.last_shift_value);av_free(s.nbits);av_free(s.larray);av_free(m.dict);avcodec_free_context(&s.avctx);
    return ferror(stdout);
}
int main(int argc,char **argv)
{
    if(argc!=2)return 2;
    av_log_set_callback(logs);
    if(!strcmp(argv[1],"float-bits"))return float_bits();
    if(!strcmp(argv[1],"mlz") || !strcmp(argv[1],"no-memory"))return mlz_cases(!strcmp(argv[1],"no-memory"));
    return transforms(!strcmp(argv[1],"float"));
}
