/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_spectrum.h"

static int AAC_RENAME(vive_spectral_band)(AACDecContext *ac,GetBitContext *gb,INTFLOAT *out,
                                          unsigned windows,int length,unsigned book,INTFLOAT scale)
{
    int start=get_bits_count(gb);uint64_t end,overflow;
    const uint8_t *values=NULL,*cubes=NULL;size_t value_bytes=0,cube_bytes=0;
    int64_t cap=UNCHECKED_BITSTREAM_READER ? -1 : gb->size_in_bits_plus8;
    size_t span=windows ? ((windows-1)*128+length)*sizeof(*out) : 0;
#if USE_FIXED
    ViveAACSpectrum *run=vive_aac_spectral_fixed;uint32_t gain=scale;
#else
    ViveAACSpectrum *run=vive_aac_spectral_float;uint32_t gain=av_float2int(scale);
    if ((gain&0x7f800000U)==0x7f800000U) return 0;
    values=(const uint8_t *)ff_aac_codebook_vector_vals[book];value_bytes=ff_vive_aac_spectral_vector_bytes(book);
    cubes=(const uint8_t *)ff_cbrt_tab;cube_bytes=sizeof(ff_cbrt_tab);
#endif
    if (!run(gb->buffer,(gb->size_in_bits+7)/8+AV_INPUT_BUFFER_PADDING_SIZE,start,cap,
           (const uint8_t *)ff_vlc_spectral[book],ff_vive_aac_spectral_table_bytes[book],values,value_bytes,
           cubes,cube_bytes,(uint8_t *)out,span,windows,length,book+1,gain,HAVE_BIGENDIAN,&end,&overflow)) {
#if USE_FIXED
        return AVERROR_INVALIDDATA;
#else
        return 0;
#endif
    }
    if (overflow) {
        av_log(ac->avctx,AV_LOG_ERROR,"error in spectral data, ESC overflow\n");
        return AVERROR_INVALIDDATA;
    }
    gb->index=end;
    return 1;
}

#if USE_FIXED
static int vive_spectral_dequant(AACDecContext *ac,int *coef,int length,int scale)
{
    uint64_t overflow;
    if (!vive_aac_spectral_dequant_fixed((uint8_t *)coef,length*sizeof(*coef),
            (const uint8_t *)ff_cbrt_tab_fixed,sizeof(ff_cbrt_tab_fixed),(uint32_t)scale,HAVE_BIGENDIAN,&overflow))
        return AVERROR_INVALIDDATA;
    if (overflow) av_log(ac->avctx,AV_LOG_ERROR,"Overflow in subband_scale()\n");
    return 0;
}
#endif
