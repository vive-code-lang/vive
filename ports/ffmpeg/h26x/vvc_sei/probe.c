/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Drive the registered decoder's typed CBS payload and lifecycle entry points. */
#include <limits.h>
#include <stdio.h>
#include "libavcodec/vvc/dec.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static VVCSEI a, b;
static VVCFrameContext frame;
static VVCSPS sps;
static H266RawSPS raw_sps;
static H266RawSEI raw;
static SEIRawMessage msg[4];
static unsigned event;
static size_t total;

static void bytes(const void *p, size_t n)
{
    if (n && fwrite(p, 1, n, stdout) != n)
        exit(2);
    total += n;
}
static void number(int64_t n) { bytes(&n, sizeof(n)); }
static void buffer(const AVBufferRef *r)
{
    number(r ? (int64_t)r->size : -1);
    if (r) {
        number(av_buffer_get_ref_count(r));
        bytes(r->data, r->size);
    }
}
static void state(const VVCSEI *s)
{
    const H2645SEI *c = &s->common;
    bytes(&s->picture_hash, sizeof(s->picture_hash));
    bytes(&s->frame_field_info, sizeof(s->frame_field_info));
    bytes(&c->display_orientation, sizeof(c->display_orientation));
    bytes(&c->mastering_display, sizeof(c->mastering_display));
    bytes(&c->ambient_viewing_environment, sizeof(c->ambient_viewing_environment));
    bytes(&c->content_light, sizeof(c->content_light));
    bytes(&c->afd, sizeof(c->afd));
    number(c->film_grain_characteristics != NULL);
    if (c->film_grain_characteristics)
        bytes(c->film_grain_characteristics, sizeof(*c->film_grain_characteristics));
    buffer(c->a53_caption.buf_ref);
    number(c->unregistered.nb_buf_ref);
    for (unsigned i = 0; i < c->unregistered.nb_buf_ref; i++)
        buffer(c->unregistered.buf_ref[i]);
    buffer(c->lcevc.info);
    buffer(c->dynamic_hdr_plus.info);
    buffer(c->dynamic_hdr_vivid.info);
}
static void snapshot(int status)
{
    fprintf(stderr, "event %u at %zu status %d\n", event++, total, status);
    number(status);
    state(&a);
    state(&b);
    number(a.common.film_grain_characteristics &&
           a.common.film_grain_characteristics == b.common.film_grain_characteristics);
}
static void message(unsigned i, unsigned kind, void *p)
{
    msg[i] = (SEIRawMessage){ .payload_type = kind, .payload = p };
}
static void decode(int count)
{
    raw.message_list.nb_messages = count;
    /* Both spelling branches in FFmpeg's diagnostics see real requests. */
    raw.nal_unit_header.nal_unit_type = (event % 2) ? VVC_PREFIX_SEI_NUT : VVC_SUFFIX_SEI_NUT;
    snapshot(ff_vvc_sei_decode(&a, &raw, &frame));
}
static void simple_messages(void)
{
    SEIRawDisplayOrientation orientation = { 0 };
    SEIRawDecodedPictureHash hash = { 0 };
    SEIRawFrameFieldInformation field = { 0 };
    SEIRawContentLightLevelInfo light = { 19, 61 };
    SEIRawAmbientViewingEnvironment ambient = { UINT32_MAX, 64000, 60000 };
    SEIRawMasteringDisplayColourVolume mastering = {
        .display_primaries_x = { 749, 502, 281 }, .display_primaries_y = { 110, 0, UINT16_MAX },
        .white_point_x = 12, .white_point_y = 24991,
        .max_display_mastering_luminance = UINT32_MAX, .min_display_mastering_luminance = 37
    };
    snapshot(ff_vvc_sei_decode(&a, NULL, &frame));
    decode(0);
    decode(-1);
    message(0, 47, &orientation);
    for (unsigned cancel = 0; cancel < 2; cancel++)
        for (unsigned k = 0; k < 12; k++) {
            orientation.display_orientation_cancel_flag = cancel;
            orientation.display_orientation_transform_type = k;
            decode(1);
        }
    message(0, 132, &hash);
    for (unsigned n = 0; n < 17; n++) {
        const unsigned kinds[] = { 0, 1, 244, 2, 3, 0 };
        hash.dph_sei_hash_type = kinds[n % 6];
        hash.dph_sei_single_component_flag = n & 1;
        for (unsigned c = 0; c < 3; c++) {
            hash.dph_sei_picture_crc[c] = 911 * c + 179 * n;
            hash.dph_sei_picture_checksum[c] = UINT32_C(0xf2040107) * c + 17513 * n;
            for (unsigned j = 0; j < 16; j++)
                hash.dph_sei_picture_md5[c][j] = 53*n + 31*c + j;
        }
        decode(1);
    }
    message(0, 168, &field);
    for (unsigned k = 0; k < 48; k++) {
        field.ffi_field_pic_flag = k & 1;
        field.ffi_bottom_field_flag = (k >> 1) & 1;
        field.ffi_source_scan_type = (k >> 2) % 6;
        field.ffi_duplicate_flag = (k >> 3) & 1;
        field.ffi_display_elemental_periods_minus1 = (k % 7) ? k * 19 : 255;
        decode(1);
    }
    message(0, 137, &mastering); message(1, 144, &light); message(2, 148, &ambient);
    decode(3);
    /* Unknown ends the list; a known malformed orientation warns and continues. */
    light.max_pic_average_light_level = 999;
    message(0, 555, NULL); message(1, 144, &light);
    decode(2);
    orientation.display_orientation_cancel_flag = 0;
    orientation.display_orientation_transform_type = 171;
    message(0, 47, &orientation);
    decode(2);
}
static void grain_messages(void)
{
    SEIRawFilmGrainCharacteristics g = {
        .fg_model_id = 1, .fg_full_range_flag = 1, .fg_colour_primaries = 152,
        .fg_transfer_characteristics = 14, .fg_matrix_coeffs = 11, .fg_blending_mode_id = 1,
        .fg_log2_scale_factor = 7, .fg_bit_depth_luma_minus8 = 4, .fg_bit_depth_chroma_minus8 = 2,
        .fg_characteristics_persistence_flag = 1
    };
    SEIRawContentLightLevelInfo light = { 77, 88 };
    const uint8_t counts[] = { 0, 2, 5, 6, 255 };
    sps.r = &raw_sps;
    sps.bit_depth = 10;
    raw_sps.vui.vui_colour_primaries = 1;
    raw_sps.vui.vui_transfer_characteristics = 16;
    raw_sps.vui.vui_matrix_coeffs = 9;
    for (unsigned c = 0; c < 3; c++)
        for (unsigned i = 0; i < 256; i++) {
            g.fg_intensity_interval_lower_bound[c][i] = c * 11 + i;
            g.fg_intensity_interval_upper_bound[c][i] = 255 - i - c;
            for (unsigned j = 0; j < 6; j++)
                g.fg_comp_model_value[c][i][j] = (int)(c * 7103 + i * 9 + j * 31) - 2111;
        }
    message(0, 19, &g); message(1, 144, &light);
    for (unsigned k = 0; k < 60; k++) {
        g.fg_characteristics_cancel_flag = k % 11 == 0;
        g.fg_separate_colour_description_present_flag = k % 3 == 0;
        frame.ps.sps = (k & 1) ? &sps : NULL;
        for (unsigned c = 0; c < 3; c++) {
            g.fg_comp_model_present_flag[c] = !((k+c) & 1);
            g.fg_num_model_values_minus1[c] = counts[(k + c) % 5];
            g.fg_num_intensity_intervals_minus1[c] = ((k+c) % 11) ? (k+c) % 4 : 255;
        }
        light.max_content_light_level = k;
        decode(2);
    }
    snapshot(ff_vvc_sei_replace(&b, &a));
    av_max_alloc(1);
    decode(2);
    av_max_alloc(INT_MAX);
    decode(2);
}
static void user_messages(void)
{
    uint8_t raw_bytes[64] = { 0xb5, 0, 0x31, 'D','T','G','1', 0x41, 0x0a };
    SEIRawUserDataRegistered reg = { .data_ref = raw_bytes, .data_length = 8 };
    SEIRawUserDataUnregistered opaque = { .data_ref = raw_bytes, .data_length = 8 };
    SEIRawContentLightLevelInfo light = { 0 };
    message(0, 4, &reg); message(1, 144, &light);
    reg.itu_t_t35_country_code = 0xb5;
    decode(2);
    raw_bytes[0] = 0xff;
    reg.itu_t_t35_country_code = 0xff;
    for (unsigned i = 0; i < 5; i++) {
        reg.data_length = i;
        light.max_content_light_level = 902+i;
        decode(2);
    }
    message(0, 5, &opaque);
    for (unsigned i = 0; i < sizeof(raw_bytes); i++)
        raw_bytes[i] = 113 * i + 41;
    for (unsigned i = 0; i < 4; i++) {
        opaque.data_length = i;
        decode(1);
    }
    snapshot(ff_vvc_sei_replace(&b, &a));
    av_max_alloc(1);
    decode(2);
    snapshot(ff_vvc_sei_replace(&b, &a));
    av_max_alloc(INT_MAX);
    snapshot(ff_vvc_sei_replace(&b, &a));
    ff_vvc_sei_reset(&a); snapshot(0);
    ff_vvc_sei_reset(&a); snapshot(0);
    ff_vvc_sei_reset(&b); snapshot(0);
}
static void diagnostic(void *ctx, int level, const char *fmt, va_list args)
{
    fprintf(stderr, "log %d ", level);
    vfprintf(stderr, fmt, args);
}

int main(void)
{
    raw.message_list.messages = msg;
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(diagnostic);
    simple_messages();
    grain_messages();
    user_messages();
    return ferror(stdout) != 0;
}
