/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MPV_ME_VECTORS_LOCAL
#include VIVE_MPV_ME_VECTORS_LOCAL
#else
#include "vive_mpv_me_vectors.h"
#endif

#define ME_VECTOR_READ(p, n) (const uint8_t *)(p), ((p) ? (n)*sizeof(*(p)) : 0)
#define ME_VECTOR_EDIT(p, n) (uint8_t *)(p), ((p) ? (n)*sizeof(*(p)) : 0)
static size_t me_macroblocks(const MPVEncContext *s)
{
    return (size_t)(s->c.mb_height-1)*s->c.mb_stride + s->c.mb_width;
}

int ff_get_best_fcode(MPVMainEncContext *m, const int16_t (*mv)[2], int type)
{
    const MPVEncContext *s = &m->s;
    uint8_t totals[8*4];
    const size_t n = me_macroblocks(s);
    uint64_t code;
    av_assert0(vive_mpv_me_fcode(ME_VECTOR_READ(mv,n),ME_VECTOR_READ(s->mb_type,n),
               ME_VECTOR_READ(s->mb_var,n),ME_VECTOR_READ(s->mc_mb_var,n),
               m->fcode_tab ? m->fcode_tab-MAX_MV : NULL,m->fcode_tab ? 2*MAX_MV+1 : 0,
               totals,sizeof(totals),s->c.mb_width,s->c.mb_height,s->c.mb_stride,s->c.mb_num,type,
               s->me.motion_est == FF_ME_ZERO,s->c.pict_type == AV_PICTURE_TYPE_B,s->me.avctx ? s->me.avctx->me_range : 0,
               s->c.msmpeg4_version != MSMP4_UNUSED,s->c.codec_id == AV_CODEC_ID_MPEG2VIDEO &&
               s->me.avctx && s->me.avctx->strict_std_compliance >= FF_COMPLIANCE_NORMAL,HAVE_BIGENDIAN,&code));
    return (int32_t)code;
}

void ff_fix_long_p_mvs(MPVEncContext *s, int type)
{
    const size_t n = me_macroblocks(s);
    const size_t blocks = (size_t)(2*s->c.mb_height-1)*s->c.b8_stride + 2*s->c.mb_width;
    int short_range = s->c.out_format == FMT_MPEG1 || s->c.msmpeg4_version != MSMP4_UNUSED;
    int range = (short_range ? 8 : 16) << s->f_code;
    av_assert0(s->c.pict_type == AV_PICTURE_TYPE_P);
    av_assert0(range <= 16 || s->c.msmpeg4_version == MSMP4_UNUSED);
    av_assert0(range <= 256 || !(s->c.codec_id == AV_CODEC_ID_MPEG2VIDEO &&
                                s->me.avctx->strict_std_compliance >= FF_COMPLIANCE_NORMAL));
    av_assert0(vive_mpv_me_fix_four(ME_VECTOR_READ(s->c.cur_pic.motion_val[0],blocks),
               ME_VECTOR_EDIT(s->mb_type,n),ME_VECTOR_EDIT(s->c.cur_pic.mb_type,n),s->c.mb_width,
               s->c.mb_height,s->c.mb_stride,s->c.b8_stride,s->f_code,short_range,
               s->me.avctx->me_range,s->me.avctx->flags & AV_CODEC_FLAG_4MV,type,
               CANDIDATE_MB_TYPE_INTER4V,HAVE_BIGENDIAN));
}

void ff_fix_long_mvs(MPVEncContext *s, uint8_t *field, int field_id, int16_t (*mv)[2],
                     int fcode, int type, int truncate)
{
    const size_t n = me_macroblocks(s);
    av_assert0(vive_mpv_me_fix_long(ME_VECTOR_READ(field,n),ME_VECTOR_EDIT(s->mb_type,n),ME_VECTOR_EDIT(mv,n),
               s->c.mb_width,s->c.mb_height,s->c.mb_stride,fcode,s->c.out_format == FMT_MPEG1 ||
               s->c.msmpeg4_version != MSMP4_UNUSED,s->me.avctx->me_range,type,field_id,truncate,
               CANDIDATE_MB_TYPE_INTRA,HAVE_BIGENDIAN));
}
#undef ME_VECTOR_READ
#undef ME_VECTOR_EDIT
