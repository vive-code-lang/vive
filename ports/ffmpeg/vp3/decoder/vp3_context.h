/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP3/VP4, Copyright (C) 2003-2004 the FFmpeg project, 2019 Peter Ross. */
bool ff_vp3_open_version(uint64_t id, uint64_t version)
{
    vp3_private(id)->version = version;
    return true;
}

bool ff_vp3_missing_vp4(uint64_t id)
{
    av_log(vp3_codec(id), AV_LOG_ERROR, "This build does not support decoding VP4.\n");
    return true;
}

bool ff_vp3_open_image(uint64_t id, uint64_t width, uint64_t height)
{
    Vp3DecodeContext *s = vp3_private(id);
    s->avctx = vp3_codec(id); s->width = width; s->height = height;
    return true;
}

bool ff_vp3_open_dsp(uint64_t id, uint64_t is_theora)
{
    AVCodecContext *c = vp3_codec(id);
    Vp3DecodeContext *s = c->priv_data;
    if (!is_theora) c->pix_fmt = AV_PIX_FMT_YUV420P;
    c->chroma_sample_location = AVCHROMA_LOC_CENTER;
    ff_hpeldsp_init(&s->hdsp, c->flags | AV_CODEC_FLAG_BITEXACT);
    ff_videodsp_init(&s->vdsp, 8);
    ff_vp3dsp_init(&s->vp3dsp);
    return true;
}

bool ff_vp3_chroma(uint64_t id, uint64_t *x, uint64_t *y, uint64_t *status)
{
    Vp3DecodeContext *s = vp3_private(id);
    *status = (int64_t)av_pix_fmt_get_chroma_sub_sample(s->avctx->pix_fmt, &s->chroma_x_shift, &s->chroma_y_shift);
    *x = s->chroma_x_shift; *y = s->chroma_y_shift;
    return true;
}

bool ff_vp3_grid(uint64_t id, uint64_t grid, uint64_t yw, uint64_t yh, uint64_t cw, uint64_t ch,
                 uint64_t luma, uint64_t chroma, uint64_t total, uint64_t v_start)
{
    Vp3DecodeContext *s = vp3_private(id);
    switch (grid) {
    case 0:
        s->y_superblock_width = yw; s->y_superblock_height = yh; s->y_superblock_count = luma;
        s->c_superblock_width = cw; s->c_superblock_height = ch; s->c_superblock_count = chroma;
        s->superblock_count = total; s->u_superblock_start = luma; s->v_superblock_start = v_start;
        break;
    case 1:
        s->macroblock_width = yw; s->macroblock_height = yh; s->macroblock_count = luma;
        s->c_macroblock_width = cw; s->c_macroblock_height = ch; s->c_macroblock_count = chroma;
        s->yuv_macroblock_count = total;
        break;
    case 2:
        s->fragment_width[0] = yw; s->fragment_height[0] = yh;
        s->fragment_width[1] = cw; s->fragment_height[1] = ch;
        s->fragment_count = total; s->fragment_start[1] = luma; s->fragment_start[2] = v_start;
        break;
    }
    return true;
}

bool ff_vp3_open_defaults(uint64_t id, uint64_t vp4)
{
    Vp3DecodeContext *s = vp3_private(id);
    return vive_vp3_codec_defaults(vp4 ? vp4_y_dc_scale_factor : vp31_dc_scale_factor, 64,
                                   vp4 ? vp4_uv_dc_scale_factor : vp31_dc_scale_factor, 64,
                                   vp4 ? (const uint8_t *)vp4_ac_scale_factor : (const uint8_t *)vp31_ac_scale_factor, 128,
                                   vp4 ? vp4_generic_dequant : vp31_intra_y_dequant, 64,
                                   vp4 ? vp4_generic_dequant : ff_mjpeg_std_chrominance_quant_tbl, 64,
                                   vp4 ? vp4_generic_dequant : vp31_inter_dequant, 64,
                                   vp4 ? vp4_filter_limit_values : vp31_filter_limit_values, 64,
                                   VP3_RW(s->coded_dc_scale_factor), VP3_RW(s->coded_ac_scale_factor),
                                   VP3_RW(s->base_matrix), VP3_RW(s->filter_limit_values), VP3_RW(s->qr_count),
                                   VP3_RW(s->qr_size), VP3_RW(s->qr_base), HAVE_BIGENDIAN);
}

bool ff_vp3_vlcs_shared(uint64_t id, uint64_t *copy)
{
    *copy = ff_thread_sync_ref(vp3_codec(id), offsetof(Vp3DecodeContext, coeff_vlc)) == FF_THREAD_IS_COPY;
    return true;
}

bool ff_vp3_vlcs_new(uint64_t id, uint64_t *ok)
{
    Vp3DecodeContext *s = vp3_private(id);
    CoeffVLCs *vlcs = av_refstruct_alloc_ext(sizeof(*vlcs), 0, NULL, free_vlc_tables);
    if (vlcs) s->coeff_vlc = vlcs;
    *ok = !!vlcs;
    return true;
}

bool ff_vp3_init_vlc(uint64_t id, uint64_t table, uint64_t theora, uint64_t vp4, uint64_t *status)
{
    Vp3DecodeContext *s = vp3_private(id);
    CoeffVLCs *set = s->coeff_vlc;
    const uint8_t *lengths, *symbols;
    int count;
    if (theora) {
        const HuffTable *huff = &s->huffman_table[table];
        count = huff->nb_entries; lengths = &huff->entries[0].len; symbols = &huff->entries[0].sym;
    } else {
        const uint8_t (*bias)[32][2] = vp4 ? vp4_bias : vp3_bias;
        count = 32; lengths = &bias[table][0][1]; symbols = &bias[table][0][0];
    }
    int ret = ff_vlc_init_from_lengths(&set->vlcs[table], 11, count, lengths, 2, symbols, 2, 1, 0, 0, s->avctx);
    if (ret >= 0) set->vlc_tabs[table] = set->vlcs[table].table;
    *status = (int64_t)ret;
    return true;
}

bool ff_vp3_static_table(uint64_t object, uint64_t table, uint64_t axis, uint64_t index)
{
    VLCInitState *state = (void *)(uintptr_t)object;
    switch (table) {
    case 0:
        VLC_INIT_STATIC_TABLE_FROM_LENGTHS(superblock_run_length_vlc, SUPERBLOCK_VLC_BITS, 34,
                                           superblock_run_length_vlc_lens, 1, NULL, 0, 0, 1, 0);
        break;
    case 1:
        VLC_INIT_STATIC_TABLE_FROM_LENGTHS(fragment_run_length_vlc, 5, 30,
                                           fragment_run_length_vlc_len, 1, NULL, 0, 0, 0, 0);
        break;
    case 2:
        VLC_INIT_STATIC_TABLE_FROM_LENGTHS(motion_vector_vlc, VP3_MV_VLC_BITS, 63,
                                           &motion_vector_vlc_table[0][1], 2, &motion_vector_vlc_table[0][0], 2, 1, -31, 0);
        break;
    case 3: ff_vlc_init_tables_from_lengths(state, 4, 8, mode_code_vlc_len, 1, NULL, 0, 0, 0, 0); break;
#if CONFIG_VP4_DECODER
    case 4:
        vp4_mv_vlc_table[axis][index] = ff_vlc_init_tables_from_lengths(state, VP4_MV_VLC_BITS, 63,
                                            &vp4_mv_vlc[axis][index][0][1], 2, &vp4_mv_vlc[axis][index][0][0], 2, 1, -31, 0);
        break;
    case 5:
        block_pattern_vlc[index] = ff_vlc_init_tables(state, 5, 14, &vp4_block_pattern_vlc[index][0][1],
                                                       2, 1, &vp4_block_pattern_vlc[index][0][0], 2, 1, 0);
        break;
#endif
    }
    return true;
}

static av_cold void init_tables_once(void)
{
    VLCInitState state = VLC_INIT_STATE(mode_code_vlc);
    av_assert0(vive_vp3_static_codebooks((uintptr_t)&state, CONFIG_VP4_DECODER));
}

bool ff_vp3_static_tables(uint64_t id)
{
    static AVOnce once = AV_ONCE_INIT;
    ff_thread_once(&once, init_tables_once);
    return true;
}

bool ff_vp3_map_blocks(uint64_t id)
{
    return init_block_mapping(vp3_private(id)) == 0;
}

static av_cold int vp3_decode_init(AVCodecContext *c)
{
    Vp3DecodeContext *s = c->priv_data;
    uint64_t status;
    return vive_vp3_decoder_init((uintptr_t)c, c->codec_tag, c->coded_width, c->coded_height,
                                 c->codec_id == AV_CODEC_ID_THEORA, s->theora_tables, CONFIG_VP4_DECODER,
                                 HAVE_BIGENDIAN, VP3_RO(ff_zigzag_direct), VP3_RW(s->idct_scantable),
                                 VP3_RW(s->idct_permutation), VP3_RW(s->qps), AVERROR_DECODER_NOT_FOUND,
                                 AVERROR_PATCHWELCOME, AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_BUG;
}
