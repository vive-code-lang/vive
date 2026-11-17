/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define ff_alac_encoder native_test_alac_encoder
#include "libavcodec/alacenc.c"
int native_entropy(uint8_t *out,int size,const int32_t *samples,int n,int width,int start)
{
    AlacEncodeContext s={ .frame_size=n,.write_sample_size=width,.rc={40,10,14,4} };
    memcpy(s.predictor_buf[0],samples,n*4);init_put_bits(&s.pbctx,out,size);
    if(start)put_bits(&s.pbctx,start,0);alac_entropy_coder(&s,0);
    int bits=put_bits_count(&s.pbctx);flush_put_bits(&s.pbctx);return bits;
}
void native_predict(const int32_t *src,int32_t *dst,int n,int width,const int32_t *coefs,int order,int quant)
{
    AlacEncodeContext s={.frame_size=n,.write_sample_size=width};s.lpc[0].lpc_order=order;s.lpc[0].lpc_quant=quant;
    memcpy(s.lpc[0].lpc_coeff,coefs,order*4);memcpy(s.sample_buf[0],src,n*4);memcpy(s.predictor_buf[0],dst,n*4);
    alac_linear_predictor(&s,0);memcpy(dst,s.predictor_buf[0],n*4);
}
void native_stereo(int32_t *left,int32_t *right,int n,int *shift,int *weight)
{
    AlacEncodeContext s={.frame_size=n};memcpy(s.sample_buf[0],left,n*4);memcpy(s.sample_buf[1],right,n*4);
    alac_stereo_decorrelation(&s);*shift=s.interlacing_shift;*weight=s.interlacing_leftweight;
    memcpy(left,s.sample_buf[0],n*4);memcpy(right,s.sample_buf[1],n*4);
}
int native_verbatim(uint8_t *dst,int size,const uint8_t *l,const uint8_t *r,int n,int depth,int ch,int start)
{
    AVCodecContext av={.sample_fmt=depth==16?AV_SAMPLE_FMT_S16P:AV_SAMPLE_FMT_S32P,.bits_per_raw_sample=depth};
    AlacEncodeContext s={.avctx=&av,.frame_size=n,.verbatim=1};init_put_bits(&s.pbctx,dst,size);
    if(start)put_bits(&s.pbctx,start,0);write_element(&s,ch==2?TYPE_CPE:TYPE_SCE,0,l,r);
    int bits=put_bits_count(&s.pbctx);flush_put_bits(&s.pbctx);return bits;
}
