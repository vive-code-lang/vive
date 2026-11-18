/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP3/VP4, Copyright (C) 2003-2004 the FFmpeg project, 2019 Peter Ross. */
bool ff_vp3_invalid_run(uint64_t context, uint64_t full)
{
    Vp3DecodeContext *s = (void *)(uintptr_t)context;
    av_log(s->avctx, AV_LOG_ERROR, "Invalid %s coded superblock run length\n", full ? "fully" : "partially");
    return true;
}

bool ff_vp3_start_list(uint64_t context, uint64_t key)
{
    Vp3DecodeContext *s = (void *)(uintptr_t)context;
    s->total_num_coded_frags = 0;
    s->coded_fragment_list[0] = key ? s->kf_coded_fragment_list : s->nkf_coded_fragment_list;
    return true;
}

bool ff_vp3_finish_plane(uint64_t context, uint64_t plane, uint64_t count, uint64_t total)
{
    Vp3DecodeContext *s = (void *)(uintptr_t)context;
    s->total_num_coded_frags = total;
    if (plane < 2) s->coded_fragment_list[plane + 1] = s->coded_fragment_list[plane] + count;
    return true;
}

bool ff_vp4_bad_mb_run(uint64_t context)
{
    Vp3DecodeContext *s = (void *)(uintptr_t)context;
    av_log(s->avctx, AV_LOG_ERROR, "Invalid run length\n");
    return true;
}

static int vp3_complete_bits(GetBitContext *gb, int start, int ok, uint64_t status, uint64_t next)
{
    if (!ok) return AVERROR_BUG;
    skip_bits_long(gb, (int)next - start);
    return (int)(int64_t)status;
}

static int unpack_superblocks(Vp3DecodeContext *s, GetBitContext *gb)
{
    const int start = get_bits_count(gb);
    uint64_t rc = AVERROR_BUG, next = start;
    int *list = s->keyframe ? s->kf_coded_fragment_list : s->nkf_coded_fragment_list;
    int ok = vive_vp3_superblocks((uintptr_t)s, VP3_INPUT(gb), start, gb->size_in_bits, s->keyframe, s->theora,
                                 s->y_superblock_count, s->c_superblock_count, HAVE_BIGENDIAN,
                                 VP3_RO(superblock_run_length_vlc), VP3_RO(fragment_run_length_vlc),
                                 s->superblock_coding, s->superblock_count, VP3_MAP(s), VP3_FRAGS(s),
                                 s->macroblock_coding, s->macroblock_count, (uint8_t *)list,
                                 (size_t)s->fragment_count * sizeof(*list), VP3_RW(s->num_kf_coded_fragment),
                                 VP3_RW(s->num_coded_frags), sizeof(Vp3Fragment), offsetof(Vp3Fragment, coding_method),
                                 AVERROR_INVALIDDATA, &rc, &next);
    return vp3_complete_bits(gb, start, ok, rc, next);
}

#if CONFIG_VP4_DECODER
static int vp4_unpack_macroblocks(Vp3DecodeContext *s, GetBitContext *gb)
{
    const int start = get_bits_count(gb);
    uint64_t rc = AVERROR_BUG, next = start;
    int ok = vive_vp4_macroblocks((uintptr_t)s, VP3_INPUT(gb), start, gb->size_in_bits, s->keyframe,
                                 s->y_superblock_width, s->y_superblock_height, s->c_superblock_width,
                                 s->c_superblock_height, s->macroblock_width, s->macroblock_height,
                                 s->c_macroblock_width, s->c_macroblock_height, s->fragment_width[0],
                                 s->fragment_height[0], s->fragment_width[1], s->fragment_height[1],
                                 s->fragment_start[1], s->fragment_start[2], s->yuv_macroblock_count,
                                 HAVE_BIGENDIAN, AVERROR_INVALIDDATA,
                                 s->macroblock_coding, s->macroblock_count, s->superblock_coding,
                                 s->yuv_macroblock_count, VP3_FRAGS(s), sizeof(Vp3Fragment),
                                 offsetof(Vp3Fragment,coding_method), (const uint8_t *)block_pattern_vlc[0],
                                 32 * sizeof(VLCElem), (const uint8_t *)block_pattern_vlc[1], 32 * sizeof(VLCElem),
                                 VP3_RO(vp4_block_pattern_table_selector), &rc, &next);
    return vp3_complete_bits(gb, start, ok, rc, next);
}
#endif

static int unpack_modes(Vp3DecodeContext *s, GetBitContext *gb)
{
    const int start = get_bits_count(gb);
    uint64_t rc = AVERROR_BUG, next = start;
    int ok = vive_vp3_modes(VP3_INPUT(gb), start, gb->size_in_bits, s->keyframe,
                           s->y_superblock_width,s->y_superblock_height,s->macroblock_width,s->macroblock_height,
                           s->fragment_width[0],s->fragment_width[1],s->fragment_start[1],s->fragment_start[2],
                           s->chroma_x_shift,s->chroma_y_shift,HAVE_BIGENDIAN, VP3_RO(ModeAlphabet),
                           VP3_RO(mode_code_vlc),s->macroblock_coding,s->macroblock_count,VP3_FRAGS(s),
                           sizeof(Vp3Fragment),offsetof(Vp3Fragment,coding_method),&rc,&next);
    return vp3_complete_bits(gb, start, ok, rc, next);
}

static int unpack_vectors(Vp3DecodeContext *s, GetBitContext *gb)
{
    const int start = get_bits_count(gb);
    uint64_t rc = AVERROR_BUG, next = start;
    uint32_t rows[14] = { 0 };
    const uint8_t *selector = NULL;
    size_t selector_count = 0;
#if CONFIG_VP4_DECODER
    if (s->version >= 2) {
        for (int a = 0; a < 2; a++) for (int m = 0; m < 7; m++)
            rows[a * 7 + m] = vp4_mv_vlc_table[a][m] - mode_code_vlc;
        selector = vp4_mv_table_selector;
        selector_count = sizeof(vp4_mv_table_selector);
    }
#endif
    int ok = vive_vp3_vectors(VP3_INPUT(gb),start,gb->size_in_bits,s->keyframe,s->version,s->y_superblock_width,
                             s->y_superblock_height,s->macroblock_width,s->macroblock_height,
                             s->fragment_width[0],s->fragment_width[1],s->chroma_x_shift,s->chroma_y_shift,HAVE_BIGENDIAN,
                             VP3_RO(fixed_motion_vector_table),VP3_RO(motion_vector_vlc),VP3_RO(mode_code_vlc),
                             VP3_RO(rows),selector,selector_count,s->macroblock_coding,s->macroblock_count,VP3_FRAGS(s),
                             sizeof(Vp3Fragment),offsetof(Vp3Fragment,coding_method),(uint8_t *)s->motion_val[0],
                             (size_t)s->fragment_width[0] * s->fragment_height[0] * 2,(uint8_t *)s->motion_val[1],
                             (size_t)s->fragment_width[1] * s->fragment_height[1] * 2,&rc,&next);
    return vp3_complete_bits(gb, start, ok, rc, next);
}

static int unpack_block_qpis(Vp3DecodeContext *s, GetBitContext *gb)
{
    const int start = get_bits_count(gb);
    uint64_t rc = AVERROR_BUG, next = start;
    int ok = vive_vp3_qindices(VP3_INPUT(gb),start,gb->size_in_bits,s->nqps,s->total_num_coded_frags,
                               (const uint8_t *)s->coded_fragment_list[0],
                               (size_t)s->total_num_coded_frags * sizeof(int),VP3_FRAGS(s),
                               sizeof(Vp3Fragment),offsetof(Vp3Fragment,qpi),HAVE_BIGENDIAN,
                               VP3_RO(superblock_run_length_vlc),&rc,&next);
    return vp3_complete_bits(gb, start, ok, rc, next);
}
