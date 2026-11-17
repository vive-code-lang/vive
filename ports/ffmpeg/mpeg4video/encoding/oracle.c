/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/mpeg4videoenc.c"

#define RECORD(value) fwrite(&(value), sizeof(value), 1, stdout)

int main(void)
{
    mpeg4_encode_init_static();
    RECORD(fcode_tab);
    RECORD(uni_DCtab_lum_bits); RECORD(uni_DCtab_lum_len);
    RECORD(uni_DCtab_chrom_bits); RECORD(uni_DCtab_chrom_len);
    RECORD(uni_mpeg4_intra_rl_bits); RECORD(uni_mpeg4_intra_rl_len);
    RECORD(uni_mpeg4_inter_rl_bits); RECORD(uni_mpeg4_inter_rl_len);

    AVCodecContext av = {0};
    AVFrame f1 = {0}, f2 = {0};
    MPVPicture pic = {.f = &f1}, next = {.f = &f2};
    Mpeg4EncContext m4 = {0};
    MPVEncContext *s = &m4.m.s;
    uint16_t matrix[64];
    for (int k = 0; k < 64; k++) matrix[k] = 1 + (k * 11) % 255;
    s->c.avctx = &av; s->c.cur_pic.ptr = &pic;
    av.time_base = (AVRational){1, 25};
    s->c.width = 102; s->c.height = 86;
    s->f_code = 2; s->b_code = 3; s->c.qscale = 7;
    for (int i = 0; i < 384; i++) {
        uint8_t data[32768];
        s->c.pict_type = 1 + i % 3; s->c.pp_time = 3; s->c.pb_time = 1;
        av.flags = (i & 1 ? AV_CODEC_FLAG_BITEXACT : 0) | (i & 2 ? AV_CODEC_FLAG_GLOBAL_HEADER : 0)
                 | (i & 4 ? AV_CODEC_FLAG_CLOSED_GOP : 0);
        av.profile = i & 1 ? AV_PROFILE_UNKNOWN : (i & 16 ? 15 : 0);
        av.level = i & 2 ? AV_LEVEL_UNKNOWN : 2;
        m4.m.max_b_frames = i & 4 ? 2 : 0; s->c.quarter_sample = !!(i & 8);
        av.strict_std_compliance = i & 16 ? FF_COMPLIANCE_VERY_STRICT : FF_COMPLIANCE_NORMAL;
        av.sample_aspect_ratio = i & 1 ? (AVRational){138, 717} : (AVRational){1, 1};
        s->c.progressive_sequence = !!(i & 32); s->c.alternate_scan = !!(i & 16);
        s->c.low_delay = !!(i & 64); s->rtp_mode = !!(i & 8); s->data_partitioning = !!(i & 4);
        s->c.no_rounding = !!(i & 32); s->picture_number = i % 7;
        s->mpeg_quant = !!(i & 64);
        av.intra_matrix = i & 1 ? matrix : NULL;
        av.inter_matrix = i & 2 ? matrix : NULL;
        f1.flags = i & 4 ? AV_FRAME_FLAG_TOP_FIELD_FIRST : 0;
        f1.pts = i - 100; f2.pts = 200 - i;
        m4.m.reordered_input_picture[1] = i & 32 ? &next : NULL;
        s->c.time = f1.pts; s->c.time_base = -2; s->c.last_time_base = -3;
        m4.time_increment_bits = 5;
        ff_set_mpeg4_time(s);
        init_put_bits(&s->pb, data, sizeof(data));
        mpeg4_encode_visual_object_header(&m4.m);
        mpeg4_encode_vol_header(&m4, i & 31, i & 7);
        ff_mpeg4_stuffing(&s->pb);
        int ret = mpeg4_encode_picture_header(&m4.m);
        int n = put_bits_count(&s->pb);
        flush_put_bits(&s->pb);
        RECORD(ret); RECORD(n);
        RECORD(s->c.time_base); RECORD(s->c.last_time_base);
        RECORD(s->partitioned_frame); RECORD(av.sample_aspect_ratio);
        fwrite(data, 1, (n + 7) / 8, stdout);
    }
    return !!ferror(stdout);
}
