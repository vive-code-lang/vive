/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/cbs_h266.c"

enum {
    RICH = 1, RECT = 2, ENTROPY = 4, INTER = 8, NO_PH = 16, NO_PPS = 32,
    NO_SPS = 64, PUBLIC = 128, SUBPIC = 256, ENTRIES = 512, SINGLE = 1024,
    OVERSIZE = 2048, INHERIT_ALF = 4096, INVALID_TILE_WRITE = 8192, CONTRADICT_INFERENCE = 16384
};

static void event(char mode, int start, int width, const char *name, const int *subs, int64_t value)
{
    printf("T %c %d %d %s", mode, start, width, name);
    if (subs)
        for (int i = 1; i <= subs[0]; ++i)
            printf("/%d", subs[i]);
    printf(" = %"PRId64"\n", value);
}

static void read_event(void *u, GetBitContext *g, int w, const char *n, const int *s, int64_t v)
{
    event('r', get_bits_count(g), w, n, s, v);
}

static void write_event(void *u, PutBitContext *p, int w, const char *n, const int *s, int64_t v)
{
    event('w', put_bits_count(p), w, n, s, v);
}

static void describe(const char *label, int status, int cursor, const H266RawSliceHeader *s)
{
    printf("%s %d %d address=%u tiles=%u entries=%u slice=%u ph=%u/%u subpic=%u/%u "
           "ref=%u/%u cabac=%u qp=%d/%d/%d/%d alf=%u/%u/%u/%u/%u lmcs=%u/%u "
           "sao=%u/%u deblock=%u/%d/%d tools=%u/%u/%u/%u/%u ext=%u/%u/%u/%u edge=%u/%u/%u\n",
           label, status, cursor, s->sh_slice_address, s->sh_num_tiles_in_slice_minus1, s->num_entry_points,
           s->sh_slice_type, s->sh_picture_header_in_slice_header_flag, s->sh_picture_header.ph_pic_parameter_set_id,
           s->sh_subpic_id, s->curr_subpic_idx, s->num_ref_idx_active[0], s->num_ref_idx_active[1],
           s->sh_cabac_init_flag, s->sh_qp_delta, s->sh_cb_qp_offset, s->sh_cr_qp_offset, s->sh_joint_cbcr_qp_offset,
           s->sh_alf_enabled_flag, s->sh_num_alf_aps_ids_luma, s->sh_alf_aps_id_luma[0], s->sh_alf_aps_id_luma[1],
           s->sh_alf_aps_id_chroma, s->sh_lmcs_used_flag, s->sh_explicit_scaling_list_used_flag,
           s->sh_sao_luma_used_flag, s->sh_sao_chroma_used_flag, s->sh_deblocking_params_present_flag,
           s->sh_luma_beta_offset_div2, s->sh_luma_tc_offset_div2, s->sh_dep_quant_used_flag,
           s->sh_sign_data_hiding_used_flag, s->sh_ts_residual_coding_disabled_flag,
           s->sh_ts_residual_coding_rice_idx_minus1, s->sh_reverse_last_sig_coeff_flag,
           s->sh_slice_header_extension_length, s->sh_slice_header_extension_data_byte[0],
           s->sh_slice_header_extension_data_byte[1], s->sh_slice_header_extension_data_byte[2],
           s->sh_entry_offset_len_minus1, s->sh_entry_point_offset_minus1[0], s->sh_entry_point_offset_minus1[1]);
}

static void direct(CodedBitstreamContext *ctx, const uint8_t *data, unsigned limit, int capacity, unsigned flags)
{
    H266RawSliceHeader *sh = av_mallocz(sizeof(*sh));
    GetBitContext gb;
    if (init_get_bits(&gb, data, limit) < 0 || !sh) exit(2);
    /* Distinguish writes completed before a later field refuses. */
    sh->sh_slice_address = 77;
    sh->sh_num_tiles_in_slice_minus1 = 19;
    sh->sh_slice_type = 41;
    sh->sh_qp_delta = -7;
    sh->num_entry_points = 17;
    sh->sh_entry_point_offset_minus1[0] = 0x9876;
    sh->sh_slice_header_extension_data_byte[0] = 0xdf;
    int ret = cbs_h266_read_slice_header(ctx, &gb, sh);
    describe("R", ret, get_bits_count(&gb), sh);
    if (!ret) {
        PutBitContext pb;
        if (flags & INVALID_TILE_WRITE) sh->sh_num_tiles_in_slice_minus1 = 2;
        if (flags & CONTRADICT_INFERENCE) sh->sh_num_ref_idx_active_override_flag ^= 1;
        uint8_t *out = av_malloc(capacity + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!out) exit(2);
        memset(out, 0xa5, capacity + AV_INPUT_BUFFER_PADDING_SIZE);
        init_put_bits(&pb, out, capacity);
        int status = cbs_h266_write_slice_header(ctx, &pb, sh);
        int count = put_bits_count(&pb);
        flush_put_bits(&pb);
        describe("W", status, count, sh);
        printf("BYTES");
        for (int i = 0; i < put_bytes_output(&pb); ++i)
            printf("%02x", out[i]);
        printf(" guard=%02x\n", out[capacity]);
        av_free(out);
    }
    av_free(sh);
}

static void configure(CodedBitstreamContext *ctx, int flags, unsigned tiles)
{
    CodedBitstreamH266Context *c = ctx->priv_data;
    H266RawSPS *sps = c->sps[0] = av_refstruct_allocz(sizeof(*sps));
    H266RawPPS *pps = c->pps[0] = av_refstruct_allocz(sizeof(*pps));
    H266RawPictureHeader *ph = c->ph_ref = av_refstruct_allocz(sizeof(*ph));
    c->vps[0] = av_refstruct_allocz(sizeof(*c->vps[0]));
    c->ph = ph;
    if (!sps || !pps || !ph || !c->vps[0]) exit(2);
    const unsigned rich = !!(flags & RICH);
    pps->num_tiles_in_pic = tiles;
    pps->num_tile_columns = tiles > 4 ? 20 : FFMIN(tiles, 2);
    pps->num_tile_rows = (tiles + pps->num_tile_columns - 1) / pps->num_tile_columns;
    for (unsigned k = 0; k < pps->num_tile_columns; ++k) pps->col_width_val[k] = 2;
    for (unsigned k = 0; k < pps->num_tile_rows; ++k) pps->row_height_val[k] = flags & OVERSIZE ? 5000 : 2 + k;
    pps->pps_rect_slice_flag = !!(flags & RECT);
    pps->pps_single_slice_per_subpic_flag = !!(flags & SINGLE);
    pps->num_slices_in_subpic[0] = pps->num_slices_in_subpic[1] = flags & SINGLE ? 1 : 2;
    pps->sub_pic_id_val[0] = 2; pps->sub_pic_id_val[1] = 5;
    for (int i = 0; i < 4; ++i) {
        pps->pps_slice_width_in_tiles_minus1[i] = 1;
        pps->pps_slice_height_in_tiles_minus1[i] = 2;
        pps->slice_height_in_ctus[i] = 4;
        sps->sps_subpic_ctu_top_left_x[i] = sps->sps_subpic_ctu_top_left_y[i] = 2 * i;
        sps->sps_subpic_width_minus1[i] = sps->sps_subpic_height_minus1[i] = 1;
    }
    sps->sps_subpic_info_present_flag = !!(flags & SUBPIC);
    sps->sps_num_subpics_minus1 = 1; sps->sps_subpic_id_len_minus1 = 2;
    sps->sps_entry_point_offsets_present_flag = !!(flags & ENTRIES);
    sps->sps_entropy_coding_sync_enabled_flag = !!(flags & ENTROPY);
    pps->pps_rpl_info_in_ph_flag = 1;
    pps->pps_qp_delta_info_in_ph_flag = !rich;
    ph->ph_inter_slice_allowed_flag = !!(flags & INTER);
    ph->ph_ref_pic_lists.rpl_ref_list[0].num_ref_entries = 2;
    ph->ph_ref_pic_lists.rpl_ref_list[1].num_ref_entries = 1;
    pps->pps_cabac_init_present_flag = !!(flags & INTER);
    sps->sps_num_extra_sh_bytes = rich;
    sps->sps_extra_sh_bit_present_flag[0] = sps->sps_extra_sh_bit_present_flag[7] = rich;
    sps->sps_chroma_format_idc = 1;
    sps->sps_alf_enabled_flag = sps->sps_ccalf_enabled_flag = rich;
    pps->pps_alf_info_in_ph_flag = !!(flags & INHERIT_ALF);
    ph->ph_alf_enabled_flag = rich;
    ph->ph_num_alf_aps_ids_luma = 2;
    ph->ph_alf_aps_id_luma[0] = 2; ph->ph_alf_aps_id_luma[1] = 6;
    ph->ph_alf_cb_enabled_flag = ph->ph_alf_cc_cb_enabled_flag = rich;
    ph->ph_alf_aps_id_chroma = 3; ph->ph_alf_cc_cb_aps_id = 4;
    ph->ph_lmcs_enabled_flag = ph->ph_explicit_scaling_list_enabled_flag = rich;
    pps->pps_slice_chroma_qp_offsets_present_flag = sps->sps_joint_cbcr_enabled_flag = rich;
    pps->pps_cu_chroma_qp_offset_list_enabled_flag = sps->sps_sao_enabled_flag = rich;
    pps->pps_deblocking_filter_override_enabled_flag = rich;
    sps->sps_dep_quant_enabled_flag = sps->sps_sign_data_hiding_enabled_flag = rich;
    sps->sps_transform_skip_enabled_flag = sps->sps_ts_residual_coding_rice_present_in_sh_flag = rich;
    sps->sps_reverse_last_sig_coeff_enabled_flag = pps->pps_slice_header_extension_present_flag = rich;
    if (flags & NO_PH) c->ph = NULL;
    if (flags & NO_PPS) av_refstruct_unref(&c->pps[0]);
    if (flags & NO_SPS) av_refstruct_unref(&c->sps[0]);
}

static void public_synthetic(CodedBitstreamContext *ctx, const uint8_t *data, unsigned bytes, unsigned flags)
{
    const uint8_t body[] = { 0x69, 0x80 };
    uint8_t *nal = av_mallocz(3 + 2 * bytes + sizeof(body) + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!nal) exit(2);
    unsigned pos = 3, zeros = 0;
    nal[2] = 1;
    for (unsigned i = 0; i < bytes; ++i) {
        if (zeros == 2 && data[i] < 4) { nal[pos++] = 3; zeros = 0; }
        nal[pos++] = data[i];
        zeros = data[i] ? 0 : zeros + 1;
    }
    memcpy(nal + pos, body, sizeof(body));
    CodedBitstreamFragment f = { 0 };
    int ret = ff_cbs_read(ctx, &f, NULL, nal, pos + sizeof(body));
    H266RawSlice *slice = f.nb_units ? f.units[0].content : NULL;
    printf("PUBLIC %d %d %u %zu\n", ret, f.nb_units, slice ? slice->header.sh_num_tiles_in_slice_minus1 : 0,
           slice ? slice->header_size : 0);
    if (ret >= 0 && slice) {
        if (flags & INVALID_TILE_WRITE) slice->header.sh_num_tiles_in_slice_minus1 = 2;
        ret = ff_cbs_write_fragment_data(ctx, &f);
        printf("PUBLICWRITE %d %d %zu\n", ret, !!f.units[0].data, f.units[0].data_size);
    }
    ff_cbs_fragment_free(&f);
    av_free(nal);
}

static void read_tape(void)
{
    uint8_t header[16];
    unsigned ordinal = 0;
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned flags = AV_RB32(header), tiles = AV_RB16(header + 4), cap = AV_RB16(header + 6);
        unsigned bits = AV_RB32(header + 8), bytes = AV_RB32(header + 12);
        uint8_t *data = av_mallocz(bytes + AV_INPUT_BUFFER_PADDING_SIZE);
        CodedBitstreamContext *ctx = NULL;
        if (!data || fread(data, 1, bytes, stdin) != bytes || ff_cbs_init(&ctx, AV_CODEC_ID_VVC, NULL) < 0) exit(2);
        configure(ctx, flags, tiles);
        ctx->trace_enable = 1; ctx->trace_read_callback = read_event; ctx->trace_write_callback = write_event;
        printf("CASE %u\n", ordinal++);
        direct(ctx, data, bits, cap, flags);
        ctx->trace_enable = 0;
        if (flags & PUBLIC) public_synthetic(ctx, data, bytes, flags);
        ff_cbs_close(&ctx);
        av_free(data);
    }
}

static int is_slice(unsigned type)
{
    return type <= VVC_RASL_NUT || (type >= VVC_IDR_W_RADL && type <= VVC_GDR_NUT);
}

static void public_tape(void)
{
    CodedBitstreamContext *ctx = NULL;
    uint8_t header[4];
    unsigned sample = 0, checked = 0;
    if (ff_cbs_init(&ctx, AV_CODEC_ID_VVC, NULL) < 0) exit(2);
    while (fread(header, 1, 4, stdin) == 4) {
        size_t n = AV_RB32(header);
        uint8_t *p = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!p || fread(p, 1, n, stdin) != n) exit(2);
        CodedBitstreamFragment f = { 0 };
        int ret = ff_cbs_read(ctx, &f, NULL, p, n);
        printf("NAL %u %d %d\n", sample++, ret, f.nb_units);
        if (ret >= 0 && f.nb_units && is_slice(f.units[0].type) && f.units[0].content) {
            CodedBitstreamUnit *u = &f.units[0];
            H266RawSlice *s = u->content;
            unsigned bits = 8 * s->header_size;
            describe("SYNTAX", ret, bits, &s->header);
            if (checked++ < 3) {
                const unsigned trims[] = { 0, 1, 3, 8, 13 };
                ctx->trace_enable = 1; ctx->trace_read_callback = read_event; ctx->trace_write_callback = write_event;
                for (unsigned k = 0; k < FF_ARRAY_ELEMS(trims); ++k)
                    if (bits >= trims[k]) direct(ctx, u->data, bits - trims[k], s->header_size + 8, 0);
                ctx->trace_enable = 0;
            }
            ret = ff_cbs_write_fragment_data(ctx, &f);
            printf("ASSEMBLED %d %zu\n", ret, f.data_size);
            if (ret >= 0) {
                fwrite(f.data, 1, f.data_size, stdout);
                putchar('\n');
            }
        }
        ff_cbs_fragment_free(&f);
        av_free(p);
    }
    ff_cbs_close(&ctx);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc != 2) return 1;
    if (!strcmp(argv[1], "tape")) read_tape();
    else if (!strcmp(argv[1], "public")) public_tape();
    else return 1;
    return ferror(stdin);
}
