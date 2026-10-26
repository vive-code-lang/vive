/* Compile this test twice against the pristine pinned source, so the real
 * static codec functions and both native sample representations are callable. */
#include "libavutil/internal.h"
#ifdef FFV1_ENCODER_REFERENCE
#include "libavcodec/ffv1enc.c"
#else
#include "libavcodec/ffv1dec.c"
#endif

static void context(FFV1Context *f, FFV1SliceContext *sc, PlaneContext *p, const int16_t *quant,
                    VlcState *bank, int states, int run)
{
    memcpy(f->quant_tables[0],quant,sizeof(f->quant_tables[0]));
    p->context_count=states;
    p->vlc_state=bank;
    sc->plane=p;
    sc->run_index=run;
}

#ifdef FFV1_ENCODER_REFERENCE
int ffv1_reference_row_put(const void *row,const void *top,const void *old,const int16_t *q,
        VlcState *bank,int states,uint8_t *wire,int cap,int w,int cell,int bits,int start,int run,int *next)
{
    FFV1Context f={0}; FFV1SliceContext sc={0}; PlaneContext p={0}; int ret;
    context(&f,&sc,&p,q,bank,states,run);
    init_put_bits(&sc.pb,wire,cap);
    if (start) put_bits(&sc.pb,start,(1u<<start)-1);
    if (cell==2) {
        int16_t *samples[]={(int16_t*)row+2,(int16_t*)top+1,(int16_t*)old};
        ret=encode_line(&f,&sc,NULL,w,samples,0,bits,AC_GOLOMB_RICE,0);
    } else {
        int32_t *samples[]={(int32_t*)row+2,(int32_t*)top+1,(int32_t*)old};
        ret=encode_line32(&f,&sc,NULL,w,samples,0,bits,AC_GOLOMB_RICE,0);
    }
    if (ret<0) return ret;
    *next=sc.run_index;
    ret=put_bits_count(&sc.pb);
    flush_put_bits(&sc.pb);
    return ret;
}
#else
int ffv1_reference_row_get(void *row,const void *top,const int16_t *q,VlcState *bank,int states,
        const uint8_t *wire,int stop,int w,int cell,int bits,int start,int run,int *next)
{
    FFV1Context f={0}; FFV1SliceContext sc={0}; PlaneContext p={0}; GetBitContext gb; int ret;
    context(&f,&sc,&p,q,bank,states,run);
    if (init_get_bits(&gb,wire,stop)<0) return AVERROR_INVALIDDATA;
    skip_bits_long(&gb,start);
    if (cell==2) {
        int16_t *samples[]={(int16_t*)top+1,(int16_t*)row+2};
        ret=decode_line(&f,&sc,&gb,w,samples,0,bits,AC_GOLOMB_RICE);
    } else {
        int32_t *samples[]={(int32_t*)top+1,(int32_t*)row+2};
        ret=decode_line32(&f,&sc,&gb,w,samples,0,bits,AC_GOLOMB_RICE);
    }
    if (ret<0) return ret;
    *next=sc.run_index;
    return get_bits_count(&gb);
}
#endif

#ifdef FFV1_ENCODER_REFERENCE
int ffv1_reference_gray0_header(uint8_t *dst, int n, int is_key)
{
    FFV1Context f={0}; FFV1SliceContext sc={0}; uint8_t key=128;
    f.slices=&sc;
    for (int i=0; i<256; i++) {
        f.quant_tables[0][0][i]=quant11[i];
        f.quant_tables[0][1][i]=11*quant11[i];
        f.quant_tables[0][2][i]=121*quant11[i];
    }
    ff_init_range_encoder(&sc.c,dst,n);
    ff_build_rac_states(&sc.c,0.05*(1LL<<32),256-8);
    put_rac(&sc.c,&key,is_key);
    if (is_key) write_header(&f);
    return ff_rac_terminate(&sc.c,0);
}
#endif

#ifdef FFV1_ENCODER_REFERENCE
uint32_t ffv1_reference_crc(const uint8_t *data, size_t size, uint32_t seed)
{
    return av_crc(av_crc_get_table(AV_CRC_32_IEEE),seed,data,size);
}
#else
int ffv1_reference_residual19(const uint8_t *data, int bytes, uint64_t state, int *used)
{
    uint8_t padded[8+AV_INPUT_BUFFER_PADDING_SIZE]={0};
    VlcState ctx;
    GetBitContext gb;
    memcpy(padded,data,bytes);
    ctx.error_sum=(uint32_t)state;
    ctx.drift=(int16_t)(state>>32);
    ctx.bias=(int8_t)(state>>48);
    ctx.count=state>>56;
    init_get_bits(&gb,padded,bytes*8);
    skip_bits_long(&gb,7);
    int value=get_vlc_symbol(&gb,&ctx,19);
    *used=get_bits_count(&gb)-7;
    return value;
}
#endif
