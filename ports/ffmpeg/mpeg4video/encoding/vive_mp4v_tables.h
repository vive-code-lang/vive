/* SPDX-License-Identifier: LGPL-2.1-or-later */
static av_cold void init_uni_dc_tab(void)
{
    vive_mp4v_fill_dc(&ff_mpeg4_DCtab_lum[0][0], sizeof(ff_mpeg4_DCtab_lum),
                      (uint8_t *)uni_DCtab_lum_bits, sizeof(uni_DCtab_lum_bits),
                      uni_DCtab_lum_len, sizeof(uni_DCtab_lum_len), HAVE_BIGENDIAN);
    vive_mp4v_fill_dc(&ff_mpeg4_DCtab_chrom[0][0], sizeof(ff_mpeg4_DCtab_chrom),
                      (uint8_t *)uni_DCtab_chrom_bits, sizeof(uni_DCtab_chrom_bits),
                      uni_DCtab_chrom_len, sizeof(uni_DCtab_chrom_len), HAVE_BIGENDIAN);
}
static av_cold void init_uni_mpeg4_rl_tab(RLTable *rl, uint32_t *bits, uint8_t *lengths)
{
    uint8_t max_run[2][32] = {{0}};
    enum { SIZE = 2 * 64 * 128 };
    vive_mp4v_fill_rl((const uint8_t *)rl->table_vlc, rl->n * sizeof(*rl->table_vlc),
                      (const uint8_t *)rl->table_run, rl->n, (const uint8_t *)rl->table_level, rl->n,
                      (uint8_t *)bits, SIZE * sizeof(*bits), lengths, SIZE,
                      &max_run[0][0], sizeof(max_run), rl->n, rl->last, HAVE_BIGENDIAN);
}
static av_cold void mpeg4_encode_init_static(void)
{
    init_uni_dc_tab();
    init_uni_mpeg4_rl_tab(&ff_mpeg4_rl_intra, uni_mpeg4_intra_rl_bits, uni_mpeg4_intra_rl_len);
    init_uni_mpeg4_rl_tab(&ff_h263_rl_inter, uni_mpeg4_inter_rl_bits, uni_mpeg4_inter_rl_len);
    vive_mp4v_fill_motion_codes(fcode_tab, sizeof(fcode_tab), MAX_MV, MAX_FCODE);
}
