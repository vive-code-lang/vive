/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/cbs_h265.h"
#include "libavcodec/cbs_internal.h"
#include "libavcodec/sei.h"
#include "libavutil/mem.h"

static H265RawSPS sps;
static H265RawVPS vps;
static CodedBitstreamH265Context hevc;

static void log_line(void *unused, int level, const char *format, va_list ap)
{
    printf("L%d ", level);
    vprintf(format, ap);
}

static void trace(int pos, int len, const char *name, const int *subs, int64_t value)
{
    printf("T%d:%d:%s", pos, len, name);
    for (int i = 0; subs && i < subs[0]; i++)
        printf("/%d", subs[i + 1]);
    printf("=%"PRId64"\n", value);
}

static void read_trace(void *unused, GetBitContext *g, int length, const char *name,
                       const int *subs, int64_t value)
{
    trace(get_bits_count(g), length, name, subs, value);
}

static void write_trace(void *unused, PutBitContext *p, int length, const char *name,
                        const int *subs, int64_t value)
{
    trace(put_bits_count(p), length, name, subs, value);
}

static void setup(int which)
{
    memset(&sps, 0, sizeof(sps));
    memset(&hevc, 0, sizeof(hevc));
    hevc.active_sps = &sps;
    hevc.sps[0] = &sps;
    hevc.vps[0] = &vps;
    vps.vps_base_layer_internal_flag = which & 1;
    vps.vps_max_layers_minus1 = 2;
    sps.chroma_format_idc = which % 3;
    sps.vui_parameters_present_flag = 1;
    sps.vui.vui_hrd_parameters_present_flag = 1;
    sps.vui.frame_field_info_present_flag = which & 1;
    sps.profile_tier_level.general_interlaced_source_flag = !!(which & 2);
    sps.profile_tier_level.general_progressive_source_flag = !!(which & 4);
    H265RawHRDParameters *r = &sps.vui.hrd_parameters;
    r->initial_cpb_removal_delay_length_minus1 = 6;
    r->au_cpb_removal_delay_length_minus1 = 5;
    r->dpb_output_delay_length_minus1 = 3;
    r->dpb_output_delay_du_length_minus1 = 4;
    r->du_cpb_removal_delay_increment_length_minus1 = 2;
    r->cpb_cnt_minus1[0] = 2;
    r->nal_hrd_parameters_present_flag = !(which & 1);
    r->vcl_hrd_parameters_present_flag = !!(which & 3);
    r->sub_pic_hrd_params_present_flag = !!(which & 2);
    r->sub_pic_cpb_params_in_pic_timing_sei_flag = !!(which & 4);
}

static void input(int type, void *object, int n)
{
    switch (type) {
    case SEI_TYPE_BUFFERING_PERIOD: {
        H265RawSEIBufferingPeriod *p = object;
        p->irap_cpb_params_present_flag = !(n & 2) && (n & 1);
        p->concatenation_flag = n & 1;
        p->au_cpb_removal_delay_delta_minus1 = 11;
        p->nal_initial_cpb_removal_offset[2] = 73;
        p->vcl_initial_alt_cpb_removal_offset[1] = 35;
        p->use_alt_cpb_params_flag = n & 1;
        break;
    }
    case SEI_TYPE_PIC_TIMING: {
        H265RawSEIPicTiming *p = object;
        int expected = 2 - 2 * sps.profile_tier_level.general_interlaced_source_flag -
                            sps.profile_tier_level.general_progressive_source_flag;
        p->source_scan_type = expected >= 0 ? expected : 2;
        p->au_cpb_removal_delay_minus1 = 23;
        p->pic_dpb_output_delay = 13;
        p->pic_dpb_output_du_delay = 19;
        p->num_decoding_units_minus1 = 2;
        p->du_common_cpb_removal_delay_flag = n & 1;
        p->num_nalus_in_du_minus1[2] = 45;
        p->du_cpb_removal_delay_increment_minus1[1] = 5;
        break;
    }
    case SEI_TYPE_PAN_SCAN_RECT: {
        H265RawSEIPanScanRect *p = object;
        p->pan_scan_rect_id = 31;
        p->pan_scan_rect_cancel_flag = n & 1;
        p->pan_scan_cnt_minus1 = 2;
        p->pan_scan_rect_left_offset[1] = -251;
        p->pan_scan_rect_bottom_offset[2] = 4000;
        break;
    }
    case SEI_TYPE_RECOVERY_POINT: {
        H265RawSEIRecoveryPoint *p = object;
        p->recovery_poc_cnt = n & 1 ? -32768 : 32767;
        p->exact_match_flag = 1;
        break;
    }
    case SEI_TYPE_FILM_GRAIN_CHARACTERISTICS: {
        H265RawFilmGrainCharacteristics *p = object;
        p->film_grain_characteristics_cancel_flag = n == 0;
        p->separate_colour_description_present_flag = n & 1;
        p->film_grain_model_id = !!(n & 2);
        p->film_grain_bit_depth_chroma_minus8 = n & 1 ? 4 : 0;
        p->comp_model_present_flag[2] = p->comp_model_present_flag[0] = 1;
        p->num_intensity_intervals_minus1[2] = 2;
        p->num_model_values_minus1[2] = 2;
        p->comp_model_value[2][2][1] = p->film_grain_model_id ? -11 : 37;
        break;
    }
    case SEI_TYPE_DISPLAY_ORIENTATION: {
        H265RawSEIDisplayOrientation *p = object;
        p->display_orientation_cancel_flag = n & 1;
        p->hor_flip = 1;
        p->anticlockwise_rotation = 0x5531;
        break;
    }
    case SEI_TYPE_ACTIVE_PARAMETER_SETS: {
        H265RawSEIActiveParameterSets *p = object;
        p->self_contained_cvs_flag = 1;
        p->num_sps_ids_minus1 = 2;
        p->active_seq_parameter_set_id[1] = 3;
        p->layer_sps_idx[0] = 1;
        p->layer_sps_idx[2] = 2;
        break;
    }
    case SEI_TYPE_DECODED_PICTURE_HASH: {
        H265RawSEIDecodedPictureHash *p = object;
        p->hash_type = n % 3;
        memset(p->picture_md5, 0x6e, sizeof(p->picture_md5));
        p->picture_crc[1] = 0x1254;
        p->picture_checksum[2] = 0x98760543;
        break;
    }
    case SEI_TYPE_TIME_CODE: {
        H265RawSEITimeCode *p = object;
        p->num_clock_ts = 3;
        p->clock_timestamp_flag[0] = p->clock_timestamp_flag[1] = 1;
        p->full_timestamp_flag[0] = 1;
        p->counting_type[0] = n % 7;
        p->seconds_value[0] = 58;
        p->n_frames[0] = 251;
        p->seconds_flag[1] = !!(n & 1);
        p->minutes_flag[1] = !!(n & 2);
        p->hours_flag[1] = !!(n & 4);
        p->time_offset_length[1] = 5;
        p->time_offset_value[1] = -16;
        break;
    }
    case SEI_TYPE_ALPHA_CHANNEL_INFO: {
        H265RawSEIAlphaChannelInfo *p = object;
        p->alpha_channel_cancel_flag = n & 1;
        p->alpha_channel_use_idc = 2;
        p->alpha_channel_bit_depth_minus8 = 7;
        p->alpha_opaque_value = 0xcafe;
        p->alpha_channel_clip_flag = !(n & 1);
        p->alpha_channel_clip_type_flag = 1;
        break;
    }
    case SEI_TYPE_THREE_DIMENSIONAL_REFERENCE_DISPLAYS_INFO: {
        H265RawSEI3DReferenceDisplaysInfo *p = object;
        p->prec_ref_display_width = 31;
        p->ref_viewing_distance_flag = n & 1;
        p->num_ref_displays_minus1 = 2;
        p->prec_ref_viewing_dist = 30;
        p->exponent_ref_display_width[1] = n == 7 ? 62 : 17;
        p->exponent_ref_viewing_distance[2] = 19;
        p->mantissa_ref_display_width[1] = 231;
        p->additional_shift_present_flag[2] = 1;
        p->num_sample_shift_plus512[2] = 239;
        break;
    }
    }
}

static void state(int ret, int pos, SEIMessageState *st)
{
    printf(" state:%d:%d:%d:%d:%d\n", ret, pos, st->extension_present,
           hevc.active_sps == &sps, hevc.active_vps == &vps);
}

enum { ROOM = 8192 };

static void snapshot(const SEIMessageTypeDescriptor *d, const void *object)
{
    if (d->type != SEI_TYPE_THREE_DIMENSIONAL_REFERENCE_DISPLAYS_INFO) {
        fwrite(object, 1, d->size, stdout);
        return;
    }
    const H265RawSEI3DReferenceDisplaysInfo *p = object;
    printf("%u/%u/%u/%u/%u\n", p->prec_ref_display_width, p->ref_viewing_distance_flag,
           p->prec_ref_viewing_dist, p->num_ref_displays_minus1,
           p->three_dimensional_reference_displays_extension_flag);
    for (int i = 0; i < 32; i++)
        printf("%u/%u/%u/%u/%u/%u/%u/%u\n", p->left_view_id[i], p->right_view_id[i],
               p->exponent_ref_display_width[i], p->mantissa_ref_display_width[i],
               p->exponent_ref_viewing_distance[i], p->mantissa_ref_viewing_distance[i],
               p->additional_shift_present_flag[i], p->num_sample_shift_plus512[i]);
}

static void compare_payload(CodedBitstreamContext *ctx, const SEIMessageTypeDescriptor *d, int variant)
{
    uint8_t wire[ROOM + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    void *obj = av_mallocz(d->size);
    setup(variant);
    input(d->type, obj, variant);
    PutBitContext pbc;
    init_put_bits(&pbc, wire, ROOM);
    put_bits(&pbc, 3, 6);
    SEIMessageState st = { .payload_type = d->type, .extension_present = !!(variant & 4) };
    int res = d->write(ctx, &pbc, obj, &st);
    int end = put_bits_count(&pbc);
    state(res, end, &st);
    flush_put_bits(&pbc);
    fwrite(wire, 1, (end + 7) / 8, stdout);

    /* Non-byte-aligned starts, truncated reads, and missing/changed SPS state.
     * Preserve partial writes into an existing, nonzero destination. */
    for (int mode = 0; mode < 7; ++mode) {
        setup(variant);
        if (mode == 2) hevc.active_sps = hevc.sps[0] = NULL;
        if (mode == 3) hevc.vps[0] = NULL;
        if (mode == 4) sps.vui_parameters_present_flag = 0;
        if (mode == 5) sps.vui.hrd_parameters.nal_hrd_parameters_present_flag =
                       sps.vui.hrd_parameters.vcl_hrd_parameters_present_flag = 0;
        int size = mode == 1 ? (end + 3) / 2 : end;
        memset(obj, d->type == SEI_TYPE_THREE_DIMENSIONAL_REFERENCE_DISPLAYS_INFO ? 0 : 0xa5, d->size);
        st = (SEIMessageState){ .payload_type = d->type, .payload_size = (size - 3 + 7) / 8 };
        GetBitContext gbc;
        init_get_bits(&gbc, wire, size);
        skip_bits_long(&gbc, 3);
        if (mode == 6) wire[0] ^= 0x18;
        res = d->read(ctx, &gbc, obj, &st);
        state(res, get_bits_count(&gbc), &st);
        snapshot(d, obj);
    }
    /* A tiny output buffer exposes the cursor and preserved prefix on a
     * refused write, including failures halfway through an indexed field. */
    for (int n = 0; n < 4; n++) {
        setup(variant);
        memset(obj, 0, d->size);
        input(d->type, obj, variant);
        st = (SEIMessageState){ .payload_type = d->type };
        init_put_bits(&pbc, wire, n);
        res = d->write(ctx, &pbc, obj, &st);
        state(res, put_bits_count(&pbc), &st);
        flush_put_bits(&pbc);
        fwrite(wire, 1, n, stdout);
    }
    av_free(obj);
}

static int timing_limit(CodedBitstreamContext *ctx, int last)
{
    const SEIMessageTypeDescriptor *d = ff_cbs_sei_h265_types;
    while (d->type != SEI_TYPE_PIC_TIMING) d++;
    H265RawSEIPicTiming *obj = av_mallocz(sizeof(*obj));
    uint8_t wire[4096 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    PutBitContext p;
    SEIMessageState st = { .payload_type = d->type };
    setup(6);
    obj->num_decoding_units_minus1 = last;
    obj->du_common_cpb_removal_delay_flag = 1;
    obj->source_scan_type = 2;
    /* For the invalid count, stop the original writer before it could reach
     * the first out-of-range array slot. The corrected writer rejects the
     * count itself and preserves the earlier bit position. */
    init_put_bits(&p, wire, last < 600 ? 4000 : 16);
    int ret = d->write(ctx, &p, obj, &st);
    int bits = put_bits_count(&p);
    printf("LIMIT write:%d:%d\n", ret, bits);
    flush_put_bits(&p);
    if (last < 600) {
        GetBitContext g;
        init_get_bits(&g, wire, bits);
        ret = d->read(ctx, &g, obj, &st);
        printf("LIMIT read:%d:%d\n", ret, get_bits_count(&g));
    } else {
        /* Independently encode just the prefix and 19-bit ue(600). */
        memset(wire, 0, sizeof(wire));
        init_put_bits(&p, wire, sizeof(wire));
        put_bits(&p, 6 + 4 + 5, 0);
        put_bits(&p, 19, last + 1);
        flush_put_bits(&p);
        GetBitContext g;
        init_get_bits(&g, wire, 34);
        ret = d->read(ctx, &g, obj, &st);
        printf("LIMIT read:%d:%d\n", ret, get_bits_count(&g));
    }
    av_free(obj);
    return 0;
}

static int public_fragments(CodedBitstreamContext *ctx)
{
    for (const SEIMessageTypeDescriptor *d = ff_cbs_sei_h265_types; d->type >= 0; d++) {
        setup(1);
        SEIRawMessage message = { .payload_type = d->type, .payload = av_mallocz(d->size) };
        input(d->type, message.payload, 1);
        unsigned nut = d->prefix ? HEVC_NAL_SEI_PREFIX : HEVC_NAL_SEI_SUFFIX;
        H265RawSEI nal = { .nal_unit_header = {.nal_unit_type = nut, .nuh_temporal_id_plus1 = 1},
                           .message_list = {.messages = &message, .nb_messages = 1} };
        CodedBitstreamFragment source = {0}, parsed = {0};
        int ret = ff_cbs_insert_unit_content(&source, -1, nut, &nal, NULL);
        if (ret < 0 || ff_cbs_write_fragment_data(ctx, &source) < 0) return 1;
        setup(1);
        ret = ff_cbs_read(ctx, &parsed, NULL, source.data, source.data_size);
        if (ret < 0 || parsed.nb_units != 1 || !parsed.units[0].content) return 1;
        H265RawSEI *result = parsed.units[0].content;
        if (result->message_list.nb_messages != 1 ||
            result->message_list.messages[0].payload_type != d->type ||
            !result->message_list.messages[0].payload_ref) return 1;
        ff_h2645_packet_uninit(&hevc.common.read_packet);
        setup(1);
        ret = ff_cbs_write_fragment_data(ctx, &parsed);
        if (ret < 0 || parsed.data_size != source.data_size ||
            memcmp(parsed.data, source.data, source.data_size)) return 1;
        printf("PUBLIC %d %zu\n", d->type, parsed.data_size);
        fwrite(parsed.data, 1, parsed.data_size, stdout);
        ff_cbs_fragment_free(&source);
        ff_cbs_fragment_free(&parsed);
        av_free(message.payload);
    }
    av_freep(&ctx->write_buffer);
    return 0;
}

static void put_ue(PutBitContext *p, unsigned value)
{
    put_bits(p, 2 * av_log2(value + 1) + 1, value + 1);
}

static int wide_displays(CodedBitstreamContext *ctx)
{
    const SEIMessageTypeDescriptor *d = ff_cbs_sei_h265_types;
    while (d->type != SEI_TYPE_THREE_DIMENSIONAL_REFERENCE_DISPLAYS_INFO) d++;
    SEIMessageState st = { .payload_type = d->type };
    uint8_t wire[32 + AV_INPUT_BUFFER_PADDING_SIZE] = {0}, output[sizeof(wire)] = {0};
    PutBitContext pb;
    init_put_bits(&pb, wire, 32);
    put_ue(&pb, 31);
    put_bits(&pb, 1, 1);
    put_ue(&pb, 31);
    put_ue(&pb, 0);
    put_ue(&pb, 0);
    put_ue(&pb, 0);
    put_bits(&pb, 6, 12);
    put_bits(&pb, 12, 0xf16);
    put_bits(&pb, 6, 32);
    put_bits32(&pb, 0x8135c3d4u);
    put_bits(&pb, 2, 1);
    int bits = put_bits_count(&pb);
    flush_put_bits(&pb);
    GetBitContext gb;
    init_get_bits(&gb, wire, bits);
    H265RawSEI3DReferenceDisplaysInfo parsed = {0};
    int ret = d->read(ctx, &gb, &parsed, &st);
    if (ret || get_bits_count(&gb) != bits) return 1;
    init_put_bits(&pb, output, sizeof(output));
    ret = d->write(ctx, &pb, &parsed, &st);
    if (ret || put_bits_count(&pb) != bits) return 1;
    flush_put_bits(&pb);
    printf("DISPLAY %x %x roundtrip=%d\n", (unsigned)parsed.mantissa_ref_display_width[0],
           (unsigned)parsed.mantissa_ref_viewing_distance[0], !memcmp(wire, output, sizeof(wire)));
    return 0;
}

int main(int argc, char **argv)
{
    CodedBitstreamContext ctx = {.priv_data = &hevc, .codec = &ff_cbs_type_h265, .trace_enable = 1,
        .trace_level = AV_LOG_INFO, .trace_read_callback = read_trace, .trace_write_callback = write_trace};
    av_log_set_callback(log_line);
    av_log_set_level(AV_LOG_TRACE);
    if (argc == 2 && !strcmp(argv[1], "public"))
        return public_fragments(&ctx);
    if (argc == 2 && !strcmp(argv[1], "wide"))
        return wide_displays(&ctx);
    if (argc == 2)
        return timing_limit(&ctx, atoi(argv[1]));
    for (const SEIMessageTypeDescriptor *d = ff_cbs_sei_h265_types; d->type >= 0; d++) {
        for (int variant = 0; variant < 8; variant++) {
            printf("PAYLOAD %d variant %d\n", d->type, variant);
            compare_payload(&ctx, d, variant);
        }
    }
    return ferror(stdout);
}
