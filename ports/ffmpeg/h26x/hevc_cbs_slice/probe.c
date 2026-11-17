/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/cbs_h265.c"

/* The private entry points expose partial headers and cursor positions that
 * the public API discards when a fragment fails. */
static void log_message(void *ignored, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_WARNING) vprintf(fmt, args);
}

static void field(int bit, int width, const char *name, const int *subs, int64_t value)
{
    printf("%d+%d %s", bit, width, name);
    for (int i = 0; subs && i < subs[0]; i++) printf("[%d]", subs[1+i]);
    printf("=%"PRId64"\n", value);
}

static void read_trace(void *unused, GetBitContext *gb, int width, const char *name, const int *subs, int64_t v)
{
    field(get_bits_count(gb), width, name, subs, v);
}

static void write_trace(void *unused, PutBitContext *pb, int width, const char *name, const int *subs, int64_t v)
{
    field(put_bits_count(pb), width, name, subs, v);
}

static void setup(unsigned mode, H265RawSliceHeader *x, H265RawSPS *s, H265RawPPS *p)
{
    memset(x, 0, sizeof(*x));
    memset(s, 0, sizeof(*s));
    memset(p, 0, sizeof(*p));
    const int intra = mode == 3, mono = mode == 4;
    x->nal_unit_header.nal_unit_type = intra ? HEVC_NAL_IDR_W_RADL : HEVC_NAL_TRAIL_R;
    x->nal_unit_header.nuh_temporal_id_plus1 = 1;
    x->first_slice_segment_in_pic_flag = mode != 1 && mode != 2;
    x->dependent_slice_segment_flag = mode == 2;
    x->slice_segment_address = x->first_slice_segment_in_pic_flag ? 0 : 6;
    x->slice_type = intra ? HEVC_SLICE_I : mode == 1 ? HEVC_SLICE_B : HEVC_SLICE_P;
    s->pic_width_in_luma_samples = 320;
    s->pic_height_in_luma_samples = mode == 8 ? 16384 : 144;
    s->log2_min_luma_coding_block_size_minus3 = 1;
    s->log2_diff_max_min_luma_coding_block_size = mode != 8;
    s->num_short_term_ref_pic_sets = 2;
    s->chroma_format_idc = !mono;
    s->bit_depth_luma_minus8 = s->bit_depth_chroma_minus8 = 2;
    s->sps_temporal_mvp_enabled_flag = s->sample_adaptive_offset_enabled_flag = 1;
    s->long_term_ref_pics_present_flag = 1;
    s->num_long_term_ref_pics_sps = mode == 6 ? 1 : 2;
    s->used_by_curr_pic_lt_sps_flag[0] = 1;
    p->dependent_slice_segments_enabled_flag = p->output_flag_present_flag = 1;
    p->num_extra_slice_header_bits = 2;
    p->pps_curr_pic_ref_enabled_flag = p->num_ref_idx_l0_default_active_minus1 = 1;
    p->lists_modification_present_flag = p->weighted_pred_flag = p->weighted_bipred_flag = 1;
    p->pps_slice_chroma_qp_offsets_present_flag = p->pps_slice_act_qp_offsets_present_flag = 1;
    p->pps_act_y_qp_offset_plus5 = 6;
    p->pps_act_cb_qp_offset_plus5 = p->pps_act_cr_qp_offset_plus3 = 4;
    p->chroma_qp_offset_list_enabled_flag = p->pps_loop_filter_across_slices_enabled_flag = 1;
    p->pps_beta_offset_div2 = -3;
    p->pps_tc_offset_div2 = 2;
    p->tiles_enabled_flag = mode != 4;
    p->entropy_coding_sync_enabled_flag = mode != 3;
    p->num_tile_columns_minus1 = mode == 8 ? 19 : 1;
    p->num_tile_rows_minus1 = p->slice_segment_header_extension_present_flag = 1;
    x->slice_reserved_flag[0] = 1;
    x->short_term_ref_pic_set_sps_flag = mode != 7;
    x->short_term_ref_pic_set_idx = 1;
    H265RawSTRefPicSet *r = mode == 7 ? &x->short_term_ref_pic_set : &s->st_ref_pic_set[1];
    r->num_negative_pics = mode == 5 ? 14 : 1;
    r->num_positive_pics = 1;
    r->used_by_curr_pic_s0_flag[0] = r->used_by_curr_pic_s1_flag[0] = 1;
    x->num_long_term_sps = x->num_long_term_pics = x->used_by_curr_pic_lt_flag[1] = 1;
    x->delta_poc_msb_present_flag[1] = 1;
    x->delta_poc_msb_cycle_lt[1] = 2;
    x->slice_temporal_mvp_enabled_flag = x->slice_sao_luma_flag = 1;
    x->slice_sao_chroma_flag = !mono;
    x->num_ref_idx_l0_active_minus1 = 1;
    x->ref_pic_list_modification_flag_l0 = x->ref_pic_list_modification_flag_l1 = 1;
    x->list_entry_l0[0] = 1;
    x->list_entry_l0[1] = 2;
    x->collocated_from_l0_flag = x->slice_type != HEVC_SLICE_B;
    x->luma_log2_weight_denom = 3;
    x->delta_chroma_log2_weight_denom = mono ? 0 : -2;
    x->luma_weight_l0_flag[1] = 1;
    x->delta_luma_weight_l0[1] = -4;
    x->luma_offset_l0[1] = 506;
    x->chroma_weight_l0_flag[0] = !mono;
    x->delta_chroma_weight_l0[0][1] = mono ? 0 : -125;
    x->chroma_offset_l0[0][0] = mono ? 0 : -1700;
    x->luma_weight_l1_flag[0] = x->chroma_weight_l1_flag[0] = 1;
    x->delta_luma_weight_l1[0] = 77;
    x->chroma_offset_l1[0][1] = 1025;
    x->slice_qp_delta = -10;
    x->slice_act_cr_qp_offset = -13;
    x->slice_beta_offset_div2 = -3;
    x->slice_tc_offset_div2 = 2;
    x->slice_loop_filter_across_slices_enabled_flag = 1;
    x->num_entry_point_offsets = mode == 8 ? HEVC_MAX_ENTRY_POINT_OFFSETS + 1 : 2;
    x->offset_len_minus1 = 7;
    x->entry_point_offset_minus1[1] = 133;
    x->slice_segment_header_extension_length = 3;
    x->slice_segment_header_extension_data_byte[2] = 245;
}

static int write_slice(CodedBitstreamContext *c, H265RawSliceHeader *x,
                       uint8_t *dst, int bytes, int prefix, int *bits)
{
    PutBitContext pb;
    memset(dst, 0, bytes + AV_INPUT_BUFFER_PADDING_SIZE);
    init_put_bits(&pb, dst, bytes);
    put_bits(&pb, prefix, 0);
    int err = cbs_h265_write_slice_segment_header(c, &pb, x);
    *bits = put_bits_count(&pb);
    flush_put_bits(&pb);
    printf("w %d %d %d %d\n", bytes, prefix, err, *bits);
    fwrite(dst, 1, (*bits + 7) / 8, stdout);
    return err;
}

static void number(int64_t value) { fwrite(&value, sizeof(value), 1, stdout); }

static void snapshot(const H265RawSliceHeader *x)
{
    fwrite(&x->nal_unit_header, sizeof(x->nal_unit_header), 1, stdout);
    fwrite(&x->short_term_ref_pic_set, sizeof(x->short_term_ref_pic_set), 1, stdout);
#define CSL0(m) number(x->m);
#define CSL1(m) for (int i = 0; i < FF_ARRAY_ELEMS(x->m); i++) number(x->m[i]);
#define CSL2(m) for (int i = 0; i < FF_ARRAY_ELEMS(x->m); i++) \
                    for (int k = 0; k < FF_ARRAY_ELEMS(x->m[i]); k++) number(x->m[i][k]);
#define CSL_PARAM(owner, member)
#include "members.inc"
#undef CSL_PARAM
#undef CSL2
#undef CSL1
#undef CSL0
}

static int read_slice(CodedBitstreamContext *c, H265RawSliceHeader *x, uint8_t *src, int limit, int prefix)
{
    GetBitContext gb;
    CodedBitstreamH265Context *h = c->priv_data;
    memset(x, 0, sizeof(*x));
    x->slice_qp_delta = 99;
    x->slice_beta_offset_div2 = 85;
    h->active_pps = NULL;
    h->active_sps = NULL;
    init_get_bits(&gb, src, limit);
    skip_bits_long(&gb, prefix);
    int err = cbs_h265_read_slice_segment_header(c, &gb, x);
    printf("r %d %d %d %d%d\n", limit, err, get_bits_count(&gb), !!h->active_pps, !!h->active_sps);
    snapshot(x);
    return err;
}

typedef struct WideField {
    const char *name;
    int i, k, start, width;
    int64_t decoded;
} WideField;

static int matches(WideField *f, const char *name, const int *subs)
{
    return !strcmp(f->name, name) && (f->i < 0 || (subs && subs[1] == f->i)) &&
           (f->k < 0 || (subs && subs[2] == f->k));
}

static void locate(void *opaque, PutBitContext *pb, int n, const char *name, const int *subs, int64_t value)
{
    WideField *f = opaque;
    if (matches(f, name, subs)) {
        f->start = put_bits_count(pb) - n;
        f->width = n;
    }
}

static void observe(void *opaque, GetBitContext *gb, int n, const char *name, const int *subs, int64_t value)
{
    WideField *f = opaque;
    if (matches(f, name, subs)) f->decoded = value;
}

static int wide_fields(CodedBitstreamContext *c, H265RawSliceHeader *x, H265RawSliceHeader *out,
                       H265RawSPS *s, H265RawPPS *p)
{
    CodedBitstreamH265Context *h = c->priv_data;
    uint8_t bytes[2048 + AV_INPUT_BUFFER_PADDING_SIZE], rewritten[sizeof(bytes)];
    WideField fields[] = {
        { .name = "poc_lsb_lt[i]", .i = 1, .k = -1 },
        { .name = "slice_segment_address", .i = -1, .k = -1 },
        { .name = "chroma_offset_l0[i][j]", .i = 0, .k = 0 },
        { .name = "chroma_offset_l1[i][j]", .i = 0, .k = 1 },
    };
    /* Signed Golomb -32768, 65535 and -60000 all occupy 33 bits. */
    const uint64_t codewords[] = { 256, 65542, 2 * 65535, 2 * 60000 + 1 };
    for (int index = 0; index < FF_ARRAY_ELEMS(fields); index++) {
        WideField f = fields[index];
        f.start = -1;
        setup(index == 1 ? 2 : index == 3 ? 1 : 0, x, s, p);
        h->sps[0] = s;
        h->pps[0] = p;
        if (index == 1) {
            s->pic_width_in_luma_samples = 7680;
            s->pic_height_in_luma_samples = 4320;
            s->log2_diff_max_min_luma_coding_block_size = 0;
        }
        s->log2_max_pic_order_cnt_lsb_minus4 = 5;
        if (index >= 2) {
            s->bit_depth_luma_minus8 = s->bit_depth_chroma_minus8 = 8;
            s->sps_range_extension_flag = 1;
            s->high_precision_offsets_enabled_flag = 1;
            if (index == 2) x->chroma_offset_l0[0][0] = -32768;
            else x->chroma_offset_l1[0][1] = -32768;
        }
        c->trace_context = &f;
        c->trace_enable = 1;
        c->trace_write_callback = locate;
        c->trace_read_callback = observe;
        PutBitContext pb;
        memset(bytes, 0, sizeof(bytes));
        init_put_bits(&pb, bytes, 2048);
        if (cbs_h265_write_slice_segment_header(c, &pb, x) < 0 || f.start < 0) return 7;
        int len = put_bits_count(&pb), width = f.width;
        flush_put_bits(&pb);
        /* Replace the located wire code independently of the C storage. */
        for (int k = 0; k < f.width; k++) {
            unsigned at = f.start + k, bit = 1u << (7 - at % 8);
            if (codewords[index] >> (f.width - 1 - k) & 1)
                bytes[at / 8] |= bit;
            else
                bytes[at / 8] &= ~bit;
        }
        memset(out, 0, sizeof(*out));
        GetBitContext gb;
        init_get_bits(&gb, bytes, len);
        if (cbs_h265_read_slice_segment_header(c, &gb, out) < 0) return 8;
        memset(rewritten, 0, sizeof(rewritten));
        init_put_bits(&pb, rewritten, 2048);
        if (cbs_h265_write_slice_segment_header(c, &pb, out) < 0) return 9;
        int wrote = put_bits_count(&pb);
        flush_put_bits(&pb);
        int64_t stored[] = { out->poc_lsb_lt[1], out->slice_segment_address,
                             out->chroma_offset_l0[0][0], out->chroma_offset_l1[0][1] };
        printf("%s %d %"PRId64" %"PRId64" %d\n", f.name, width, f.decoded, stored[index],
               wrote == len && !memcmp(bytes, rewritten, (len + 7) / 8));
    }
    return 0;
}

int main(int argc, char **argv)
{
    CodedBitstreamH265Context h = {0};
    CodedBitstreamContext c = { .priv_data = &h, .trace_level = AV_LOG_TRACE,
                                .trace_read_callback = read_trace, .trace_write_callback = write_trace };
    H265RawSliceHeader *x = av_mallocz(sizeof(*x)), *readback = av_mallocz(sizeof(*x));
    H265RawSPS *s = av_mallocz(sizeof(*s));
    H265RawPPS *p = av_mallocz(sizeof(*p));
    uint8_t stream[2048 + AV_INPUT_BUFFER_PADDING_SIZE], short_output[sizeof(stream)];
    av_log_set_callback(log_message);
    if (argc > 1 && !strcmp(argv[1], "widths")) {
        int err = wide_fields(&c, x, readback, s, p);
        av_free(x);
        av_free(readback);
        av_free(p);
        av_free(s);
        return err;
    }
    for (unsigned mode = 0; mode < 9; mode++) {
        setup(mode, x, s, p);
        h.sps[0] = s;
        h.pps[0] = p;
        c.trace_enable = 1;
        int bits, prefix = mode % 7 + 1;
        int status = write_slice(&c, x, stream, 2048, prefix, &bits);
        if (mode == 5 || mode == 8) {
            if (status != (mode == 5 ? AVERROR_INVALIDDATA : AVERROR_PATCHWELCOME)) return 2;
            continue;
        }
        if (status < 0 || read_slice(&c, readback, stream, bits, prefix) < 0) return 3;
        c.trace_enable = 0;
        for (int end = prefix; end < bits; end++)
            read_slice(&c, readback, stream, end, prefix);
        h.pps[0] = NULL;
        if (read_slice(&c, readback, stream, bits, prefix) >= 0) return 4;
        h.pps[0] = p;
        h.sps[0] = NULL;
        if (read_slice(&c, readback, stream, bits, prefix) >= 0) return 5;
        h.sps[0] = s;
        for (int space = 1; space < (bits + 7) / 8; space++) {
            int short_bits;
            write_slice(&c, x, short_output, space, prefix, &short_bits);
        }
        if (mode != 2) {
            x->slice_beta_offset_div2 = 0;
            if (write_slice(&c, x, short_output, 2048, prefix, &bits) != AVERROR_INVALIDDATA) return 6;
        }
    }
    av_free(x);
    av_free(readback);
    av_free(p);
    av_free(s);
    return ferror(stdout);
}
