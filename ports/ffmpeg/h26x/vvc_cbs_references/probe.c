/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/cbs_h266.c"

enum { STRUCT, LISTS, WEIGHTS };
typedef union Model {
    H266RefPicListStruct ref;
    H266RefPicLists lists;
    H266RawPredWeightTable weights;
} Model;

static CodedBitstreamH266Context codec;
static CodedBitstreamContext ctx;
static H266RawSPS sps;
static H266RawPPS pps;
static H266RawVPS vps;
static H266RefPicLists weight_refs;
static uint8_t active[2];
static int side, slot, mode, cases, reads, writes;

static void field(int position, int length, const char *name, const int *subs, int64_t value)
{
    printf(" %d+%d %s", position, length, name);
    for (int i = 1; subs && i <= subs[0]; i++)
        printf("[%d]", subs[i]);
    printf("=%"PRId64"\n", value);
}
static void trace_read(void *unused, GetBitContext *g, int n, const char *name, const int *subs, int64_t value)
{
    field(get_bits_count(g), n, name, subs, value);
}
static void trace_write(void *unused, PutBitContext *p, int n, const char *name, const int *subs, int64_t value)
{
    field(put_bits_count(p), n, name, subs, value);
}
static void log_read(void *unused, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        fputs(" log ", stdout);
        vprintf(fmt, args);
    }
}

static int read_model(GetBitContext *g, Model *m)
{
    if (mode == STRUCT)
        return cbs_h266_read_ref_pic_list_struct(&ctx, g, &m->ref, side, slot, &sps);
    if (mode == LISTS)
        return cbs_h266_read_ref_pic_lists(&ctx, g, &sps, &pps, &m->lists);
    return cbs_h266_read_pred_weight_table(&ctx, g, &sps, &pps, &weight_refs,
                                           pps.pps_wp_info_in_ph_flag ? NULL : active, &m->weights);
}
static int write_model(PutBitContext *p, Model *m)
{
    if (mode == STRUCT)
        return cbs_h266_write_ref_pic_list_struct(&ctx, p, &m->ref, side, slot, &sps);
    if (mode == LISTS)
        return cbs_h266_write_ref_pic_lists(&ctx, p, &sps, &pps, &m->lists);
    return cbs_h266_write_pred_weight_table(&ctx, p, &sps, &pps, &weight_refs,
                                            pps.pps_wp_info_in_ph_flag ? NULL : active, &m->weights);
}

static void list_state(const H266RefPicListStruct *r)
{
    printf(" ref %u %u", r->num_ref_entries, r->ltrp_in_header_flag);
    for (int i = 0; i < FFMIN(r->num_ref_entries, VVC_MAX_REF_ENTRIES); i++)
        printf(" %u/%u/%u/%u/%u/%u",r->inter_layer_ref_pic_flag[i],r->st_ref_pic_flag[i],
               r->abs_delta_poc_st[i],r->strp_entry_sign_flag[i],r->rpls_poc_lsb_lt[i],r->ilrp_idx[i]);
    putchar('\n');
}
static void state(const Model *m)
{
    if (mode == STRUCT) {
        list_state(&m->ref);
    } else if (mode == LISTS) {
        for (int n = 0; n < 2; n++) {
            printf(" list %d %u %u\n", n, m->lists.rpl_sps_flag[n], m->lists.rpl_idx[n]);
            list_state(&m->lists.rpl_ref_list[n]);
            for (int i = 0; i < FFMIN(m->lists.rpl_ref_list[n].num_ref_entries, VVC_MAX_REF_ENTRIES); i++)
                printf(" lt %u/%u/%u\n", m->lists.poc_lsb_lt[n][i],
                       m->lists.delta_poc_msb_cycle_present_flag[n][i], m->lists.delta_poc_msb_cycle_lt[n][i]);
        }
    } else {
        const H266RawPredWeightTable *p = &m->weights;
        printf(" weights %u/%d %u/%u\n", p->luma_log2_weight_denom, p->delta_chroma_log2_weight_denom,
               p->num_weights_l0, p->num_weights_l1);
        /* This structure has identical layout in all three builds. Zeroed
         * storage also reveals any side effect on an inferred or inactive row. */
        for (size_t i = 0; i < sizeof(*p); i++)
            printf("%02x", ((const uint8_t *)p)[i]);
        putchar('\n');
    }
}

static int read_case(const uint8_t *data, int capacity, int start, Model *m, int observe)
{
    GetBitContext g;
    if (init_get_bits(&g, data, capacity) < 0)
        return -1;
    skip_bits_long(&g, start);
    int ret = read_model(&g, m);
    reads++;
    if (observe) {
        printf("read %d %d/%d\n", ret, get_bits_count(&g), capacity);
        state(m);
    }
    return ret;
}

static int encoded(const Model *initial, uint8_t *data, size_t bytes, int start, int *bits, int observe)
{
    Model scratch = *initial;
    PutBitContext p;
    init_put_bits(&p, data, bytes);
    if (start)
        put_bits(&p, start, 0);
    int ret = write_model(&p, &scratch);
    *bits = put_bits_count(&p);
    flush_put_bits(&p);
    writes++;
    if (observe) {
        printf("write %d %d/%zu", ret, *bits, bytes);
        for (size_t i = 0; i < bytes + 2; i++)
            printf(" %02x", data[i]);
        putchar('\n');
        state(&scratch);
    }
    return ret;
}

static void exercise(Model *m, int id)
{
    uint8_t encoded_data[1400 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    uint8_t small[12 + AV_INPUT_BUFFER_PADDING_SIZE];
    int bits, unused, start = id % 6;
    printf("case %d %d\n", mode, id);
    cases++;
    if (encoded(m, encoded_data, 1400, start, &bits, 0) >= 0) {
        int sizes[] = {start, start + (bits - start) / 3, FFMAX(start, bits - 1), bits};
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(sizes); i++) {
            Model parsed = {0};
            read_case(encoded_data, sizes[i], start, &parsed, 1);
        }
    }
    for (size_t n = 1; n <= 8; n *= 2) {
        memset(small, 0xa5, sizeof(small));
        encoded(m, small, n, start, &unused, 1);
    }
}

static void setup(int kind)
{
    mode = kind;
    memset(&sps, 0, sizeof(sps));
    memset(&pps, 0, sizeof(pps));
    memset(&weight_refs, 0, sizeof(weight_refs));
    active[0] = active[1] = 0;
    side = slot = 0;
    sps.sps_video_parameter_set_id = 1;
    sps.nal_unit_header.nuh_layer_id = 11;
    codec.vps[1] = &vps;
    vps.vps_max_layers_minus1 = 2;
    vps.vps_layer_id[0] = 2;
    vps.vps_layer_id[1] = 6;
    vps.vps_layer_id[2] = 11;
    vps.vps_direct_ref_layer_flag[2][0] = vps.vps_direct_ref_layer_flag[2][1] = 1;
}

static void reference_cases(void)
{
    for (int k = 0; k < 100; k++) {
        setup(STRUCT);
        side = k & 1;
        slot = k & 2 ? 2 : 0;
        sps.sps_num_ref_pic_lists[side] = 2;
        sps.sps_long_term_ref_pics_flag = !!(k & 4);
        sps.sps_inter_layer_prediction_enabled_flag = !!(k & 8);
        sps.sps_weighted_bipred_flag = !!(k & 16);
        sps.sps_log2_max_pic_order_cnt_lsb_minus4 = (k % 3) * 4;
        if (k == 97) codec.vps[1] = NULL;
        if (k == 98) sps.nal_unit_header.nuh_layer_id = 63;
        if (k == 99) sps.nal_unit_header.nuh_layer_id = 2;
        Model m = {0};
        H266RefPicListStruct *r = &m.ref;
        r->num_ref_entries = k < 4 ? k : k % 9 == 0 ? VVC_MAX_REF_ENTRIES : 6;
        r->ltrp_in_header_flag = sps.sps_long_term_ref_pics_flag && (slot == 2 || (k & 1));
        for (int i = 0; i < r->num_ref_entries; i++) {
            r->inter_layer_ref_pic_flag[i] = sps.sps_inter_layer_prediction_enabled_flag && (i + k) % 3 == 0;
            r->st_ref_pic_flag[i] = !sps.sps_long_term_ref_pics_flag || i % 2;
            r->abs_delta_poc_st[i] = (k + i) % 3 ? 25 : 0;
            r->strp_entry_sign_flag[i] = (i + k) % 2;
            r->rpls_poc_lsb_lt[i] = (i + k) % 16;
            r->ilrp_idx[i] = i & 1;
        }
        exercise(&m, k);
    }
    for (int k = 0; k < 48; k++) {
        setup(LISTS);
        pps.pps_rpl1_idx_present_flag = k & 1;
        sps.sps_long_term_ref_pics_flag = 1;
        sps.sps_log2_max_pic_order_cnt_lsb_minus4 = 4;
        Model m = {0};
        for (int l = 0; l < 2; l++) {
            int n = sps.sps_num_ref_pic_lists[l] = (k >> (l + 1)) % 4;
            for (int i = 0; i < n; i++) {
                H266RefPicListStruct *p = &sps.sps_ref_pic_list_struct[l][i];
                p->num_ref_entries = i + 1;
                p->ltrp_in_header_flag = 1;
            }
            m.lists.rpl_sps_flag[l] = n && ((k >> 2) & 1);
            if (n && l == 1 && !pps.pps_rpl1_idx_present_flag)
                m.lists.rpl_sps_flag[l] = m.lists.rpl_sps_flag[0];
            m.lists.rpl_idx[l] = n && m.lists.rpl_sps_flag[l] && (l == 0 || pps.pps_rpl1_idx_present_flag) ? n - 1 : 0;
            if (l && n > 1 && !pps.pps_rpl1_idx_present_flag && m.lists.rpl_sps_flag[l])
                m.lists.rpl_idx[1] = m.lists.rpl_idx[0];
            m.lists.rpl_ref_list[l].num_ref_entries = 2;
            m.lists.rpl_ref_list[l].ltrp_in_header_flag = 1;
            for (int j = 0; j < 3; j++) {
                m.lists.poc_lsb_lt[l][j] = 251 - j;
                m.lists.delta_poc_msb_cycle_present_flag[l][j] = (j + k) & 1;
                m.lists.delta_poc_msb_cycle_lt[l][j] = 1023 - j;
            }
        }
        exercise(&m, k);
    }
}

static void weight_cases(void)
{
    for (int k = 0; k < 96; k++) {
        setup(WEIGHTS);
        Model m = {0};
        H266RawPredWeightTable *w = &m.weights;
        sps.sps_chroma_format_idc = k % 4;
        pps.pps_wp_info_in_ph_flag = !!(k & 4);
        pps.pps_weighted_bipred_flag = !!(k & 8);
        w->luma_log2_weight_denom = k & 7;
        w->delta_chroma_log2_weight_denom = sps.sps_chroma_format_idc ? 7 - (k & 7) : 0;
        int n0 = weight_refs.rpl_ref_list[0].num_ref_entries = active[0] = k % 16;
        int n1 = weight_refs.rpl_ref_list[1].num_ref_entries = active[1] = (k / 3) % 16;
        w->num_weights_l0 = w->num_l0_weights = n0;
        w->num_weights_l1 = w->num_l1_weights = pps.pps_weighted_bipred_flag ? n1 : 0;
#define FILL(side, count) do {                                                                 \
        for (int i = 0; i < count; ++i) {                                                       \
            int luma = w->luma_weight_l##side##_flag[i] = (i ^ k) & 1;                         \
            int chroma = w->chroma_weight_l##side##_flag[i] = sps.sps_chroma_format_idc && i % 3; \
            if (luma) { w->delta_luma_weight_l##side[i] = -128; w->luma_offset_l##side[i] = 127; } \
            if (chroma) for (int j = 0; j < 2; j++) {                                          \
                w->delta_chroma_weight_l##side[i][j] = j ? 127 : -128;                         \
                w->delta_chroma_offset_l##side[i][j] = j ? 508 : -512;                         \
            }                                                                                   \
        }                                                                                       \
    } while (0)
        FILL(0, n0); FILL(1, n1);
#undef FILL
        if (k == 90) w->luma_log2_weight_denom = 8;
        if (k == 91) w->delta_chroma_log2_weight_denom = -11;
        if (k == 92) w->num_weights_l0 = 42;
        if (k == 93) w->delta_chroma_offset_l0[1][0] = 509;
        exercise(&m, k);
    }
}

static void bits_ue(PutBitContext *p, uint32_t value)
{
    unsigned v = value + 1, n = av_log2(v);
    if (n)
        put_bits(p, n, 0);
    put_bits(p, n + 1, v);
}
static void width_cases(void)
{
    uint8_t stream[64 + AV_INPUT_BUFFER_PADDING_SIZE];
    for (int kind = 0; kind < 4; kind++) {
        setup(kind == 2 ? LISTS : STRUCT);
        memset(stream, 0, sizeof(stream));
        PutBitContext p;
        init_put_bits(&p, stream, sizeof(stream) - AV_INPUT_BUFFER_PADDING_SIZE);
        if (kind == 0) {
            bits_ue(&p, 2);
            bits_ue(&p, 0); put_bits(&p, 1, 1);
            sps.sps_weighted_pred_flag = 1;
            bits_ue(&p, 256); put_bits(&p, 1, 1);
        } else if (kind == 1) {
            sps.sps_long_term_ref_pics_flag = 1;
            sps.sps_num_ref_pic_lists[0] = 1;
            sps.sps_log2_max_pic_order_cnt_lsb_minus4 = 12;
            bits_ue(&p, 1); put_bits(&p, 1, 0); put_bits(&p, 1, 0); put_bits(&p, 16, 0xabcd);
        } else if (kind == 2) {
            sps.sps_long_term_ref_pics_flag = 1;
            bits_ue(&p, 1); put_bits(&p, 1, 0); put_bits(&p, 4, 9);
            put_bits(&p, 1, 1); bits_ue(&p, 0x12345); bits_ue(&p, 0);
        } else {
            vps.vps_max_layers_minus1 = 63;
            for (int i = 0; i < 64; i++)
                vps.vps_layer_id[i] = i;
            memset(vps.vps_direct_ref_layer_flag, 0, sizeof(vps.vps_direct_ref_layer_flag));
            vps.vps_direct_ref_layer_flag[1][0] = 1;
            sps.nal_unit_header.nuh_layer_id = 0;
            sps.sps_inter_layer_prediction_enabled_flag = 1;
            bits_ue(&p, 1); put_bits(&p, 1, 1); bits_ue(&p, 0);
        }
        int n = put_bits_count(&p);
        flush_put_bits(&p);
        Model m = {0};
        GetBitContext g;
        init_get_bits(&g, stream, n);
        int ret = read_model(&g, &m);
        unsigned value = kind == 0 ? m.ref.abs_delta_poc_st[1] : kind == 1 ? m.ref.rpls_poc_lsb_lt[0] :
                         kind == 2 ? m.lists.delta_poc_msb_cycle_lt[0][0] : m.ref.ilrp_idx[0];
        printf("%d %d %d %d %u\n", kind, ret, get_bits_count(&g), n, value);
    }
}

int main(int argc, char **argv)
{
    ctx.priv_data = &codec;
    if (argc == 2 && !strcmp(argv[1], "widths")) {
        av_log_set_level(AV_LOG_QUIET);
        width_cases();
    } else {
        av_log_set_callback(log_read);
        ctx.trace_enable = 1;
        ctx.trace_read_callback = trace_read;
        ctx.trace_write_callback = trace_write;
        reference_cases();
        weight_cases();
        printf("summary %d %d %d\n", cases, reads, writes);
    }
    return ferror(stdout);
}
