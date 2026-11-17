/* SPDX-License-Identifier: LGPL-2.1-or-later */
void ff_write_pass1_stats(MPVMainEncContext *const m)
{
    const MPVEncContext *s = &m->s;
    const MPVPicture *p = s->c.cur_pic.ptr;
    const int64_t fields[] = {
        p->display_picture_number, p->coded_picture_number, s->c.pict_type, p->f->quality,
        s->i_tex_bits, s->p_tex_bits, s->mv_bits, s->misc_bits, s->f_code, s->b_code,
        m->mc_mb_var_sum, m->mb_var_sum, s->i_count, m->header_bits
    };
    vive_rc_stats_write((const uint8_t *)fields, sizeof(fields), (uint8_t *)s->c.avctx->stats_out, 256,
                        HAVE_BIGENDIAN);
}
