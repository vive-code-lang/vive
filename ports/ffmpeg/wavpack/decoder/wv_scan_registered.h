/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_scan_exports.h"

typedef struct WvFieldJob {
    AVCodecContext *av;
    WavpackFrameContext *s;
    const uint8_t *base;
} WvFieldJob;

static WvFieldJob *wv_field_job(uint64_t handle) { return (WvFieldJob *)(uintptr_t)handle; }

bool ff_vive_wv_field_log(uint64_t handle, uint64_t event, uint64_t arg, uint64_t other)
{
    AVCodecContext *av = wv_field_job(handle)->av;
    static const char *const messages[] = {
        NULL, "Truncated WavPack metadata header", NULL, NULL, "Too many decorrelation terms", "Invalid decorrelation weights",
        "Invalid decorrelation history", NULL, "Invalid hybrid profile", NULL, NULL, NULL, NULL, NULL, NULL,
        "Insufficient channel information", NULL, NULL, NULL, "Invalid custom sample rate.", "Too small EXTRABITS",
        "No block with decorrelation terms", "No block with decorrelation weights", "No block with decorrelation samples",
        "No block with entropy info", "Hybrid config not found", "Float information not found", "Packed samples not found",
        "Invalid PCM/DSD mix encountered",
    };
    switch (event) {
    case 2: av_log(av, AV_LOG_ERROR, "Got incorrect block %02X with size -1\n", (unsigned)arg); break;
    case 3: av_log(av, AV_LOG_ERROR, "Block size %i is out of bounds\n", (int)other); break;
    case 7: av_log(av, AV_LOG_ERROR, "Entropy vars size should be %i, got %i.\n", (int)arg, (int)other); break;
    case 9: av_log(av, AV_LOG_ERROR, "Invalid INT32INFO, size = %i\n", (int)arg); break;
    case 10: av_log(av, AV_LOG_ERROR, "Invalid INT32INFO, extra_bits = %d (> 30)\n", (int)arg); break;
    case 11: av_log(av, AV_LOG_ERROR, "Invalid INT32INFO, shift = %d (> 31)\n", (int)arg); break;
    case 12: av_log(av, AV_LOG_ERROR, "Invalid FLOATINFO, size = %i\n", (int)arg); break;
    case 13: av_log(av, AV_LOG_ERROR, "Invalid FLOATINFO, shift = %d (> 31)\n", (int)arg); break;
    case 14: av_log(av, AV_LOG_ERROR, "Invalid EXTRABITS, size = %i\n", (int)arg); break;
    case 16: av_log(av, AV_LOG_ERROR, "Invalid channel info size %d\n", (int)arg); break;
    case 17: av_log(av, AV_LOG_ERROR, "Invalid DSD_DATA, size = %i\n", (int)arg); break;
    case 18: av_log(av, AV_LOG_ERROR, "Invalid DSD encoding mode: %d\n", (int)arg); break;
    default: av_log(av, AV_LOG_ERROR, "%s\n", messages[event]); break;
    }
    return true;
}

bool ff_vive_wv_int_state(uint64_t handle, uint64_t bits, uint64_t shift, uint64_t mask_and, uint64_t mask_or)
{
    WavpackFrameContext *s = wv_field_job(handle)->s;
    s->extra_bits = bits; s->shift = shift; s->and = mask_and; s->or = mask_or;
    return true;
}

bool ff_vive_wv_float_state(uint64_t handle, uint64_t flags, uint64_t shift, uint64_t exponent)
{
    WavpackFrameContext *s = wv_field_job(handle)->s;
    s->float_flag = flags; s->float_shift = shift; s->float_max_exp = exponent;
    return true;
}

bool ff_vive_wv_term_count(uint64_t handle, uint64_t terms)
{
    wv_field_job(handle)->s->terms = terms;
    return true;
}

bool ff_vive_wv_primary_plane(uint64_t handle, uint64_t at, uint64_t size, uint64_t capacity, uint64_t *code)
{
    WvFieldJob *j = wv_field_job(handle);
    *code = init_get_bits8(&j->s->gb, j->base + at, size);
    j->s->residual_extent = capacity;
    return true;
}

bool ff_vive_wv_correction_plane(uint64_t handle, uint64_t at, uint64_t size, uint64_t *code)
{
    WvFieldJob *j = wv_field_job(handle);
    *code = init_get_bits8(&j->s->gb_extra_bits, j->base + at, size);
    return true;
}

bool ff_vive_wv_install_correction(uint64_t handle, uint64_t capacity, uint64_t crc)
{
    WavpackFrameContext *s = wv_field_job(handle)->s;
    s->extra_extent = capacity;
    s->crc_extra_bits = crc;
    return true;
}

bool ff_vive_wv_dsd_plane(uint64_t handle, uint64_t at, uint64_t size)
{
    WvFieldJob *j = wv_field_job(handle);
    bytestream2_init(&j->s->gbyte, j->base + at, size);
    return true;
}

bool ff_vive_wv_extra_state(uint64_t handle, uint64_t has)
{
    wv_field_job(handle)->s->got_extra_bits = has;
    return true;
}
