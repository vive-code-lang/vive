/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include "libavcodec/mpegvideoenc.h"

int main(void)
{
    static MPVMainEncContext main_ctx;
    static AVCodecContext av;
    static uint8_t fc[2*MAX_MV+1], field[22];
    static uint16_t types[22], var[22], mc[22];
    static uint32_t picture[22];
    static int16_t mv[22][2], blocks[80][2];
    MPVEncContext *s = &main_ctx.s;
    s->me.avctx = &av;
    s->mb_type = types; s->mb_var = var; s->mc_mb_var = mc;
    s->c.cur_pic.mb_type = picture; s->c.cur_pic.motion_val[0] = blocks;
    s->c.mb_width = 4; s->c.mb_height = 3; s->c.mb_stride = 7; s->c.b8_stride = 13;
    s->c.mb_num = 12; s->c.out_format = FMT_MPEG1;
    main_ctx.fcode_tab = fc+MAX_MV;
    for (int i = -MAX_MV; i <= MAX_MV; i++) {
        unsigned v = i < 0 ? -i : i;
        int f = 1;
        while (v >= (8U << f) && f < 7) f++;
        fc[i+MAX_MV] = f;
    }
    for (int test = 0; test < 512; test++) {
        s->me.motion_est = test%11 ? FF_ME_EPZS : FF_ME_ZERO;
        s->c.pict_type = test&1 ? AV_PICTURE_TYPE_B : AV_PICTURE_TYPE_P;
        s->c.msmpeg4_version = test%7 ? MSMP4_UNUSED : MSMP4_V2;
        s->c.codec_id = test%3 ? AV_CODEC_ID_MPEG2VIDEO : AV_CODEC_ID_MPEG4;
        s->f_code = s->c.msmpeg4_version == MSMP4_UNUSED ? 1+(test%4) : 1;
        av.strict_std_compliance = test&2 ? FF_COMPLIANCE_NORMAL : FF_COMPLIANCE_UNOFFICIAL;
        av.me_range = test%5 ? 7+(test%43) : 0;
        av.flags = test&4 ? AV_CODEC_FLAG_4MV : 0;
        for (int i = 0; i < 22; i++) {
            mv[i][0] = ((test*7+i*17)%135)-67;
            mv[i][1] = ((test*3+i*13)%93)-46;
            field[i] = (test+i)%2;
            types[i] = 1+((test+i*5)&15);
            var[i] = (test+i*15)%128;
            mc[i] = (test+3*i)%119;
            picture[i] = 133+i;
        }
        for (int i = 0; i < 80; i++) {
            blocks[i][0] = (i+3*test)%119-59;
            blocks[i][1] = (i+7*test)%83-42;
        }
        int32_t code = ff_get_best_fcode(&main_ctx,mv,CANDIDATE_MB_TYPE_INTER);
        s->c.pict_type = AV_PICTURE_TYPE_P;
        ff_fix_long_p_mvs(s,CANDIDATE_MB_TYPE_INTRA);
        ff_fix_long_mvs(s,test&8 ? field : NULL,(test>>4)&1,mv,s->f_code,
                        CANDIDATE_MB_TYPE_INTER,!!(test&32));
        if (fwrite(&code,sizeof(code),1,stdout) != 1 || fwrite(mv,sizeof(mv),1,stdout) != 1 ||
            fwrite(types,sizeof(types),1,stdout) != 1 || fwrite(picture,sizeof(picture),1,stdout) != 1)
            return 1;
    }
}
