/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_RPU_ADAPTER_H
#define VIVE_DOVI_RPU_ADAPTER_H
#include "h26x_bit_context.h"
#include "vive_dovi.h"

typedef struct DoviPacket {
    DOVIContext *ctx;
    GetBitContext bits;
    const uint8_t *data;
    size_t size;
} DoviPacket;

static inline DoviPacket *dvr(uint64_t job)
{
    return (DoviPacket *)(uintptr_t)job;
}

#define DV_SERVICE(name, ...) bool name(__VA_ARGS__); bool name(__VA_ARGS__)
#define DVR(name, ...) DV_SERVICE(ff_vive_dvr_##name, __VA_ARGS__)

DVR(clear, uint64_t job)
{
    ff_dovi_ctx_unref(dvr(job)->ctx);
    return true;
}

DVR(nal, uint64_t job, uint64_t *prefix)
{
    DoviPacket *packet = dvr(job);
    *prefix = *packet->data++;
    packet->size--;
    return true;
}

DVR(emdf, uint64_t job, uint64_t *status)
{
    DoviPacket *packet = dvr(job);
    int ret = init_get_bits8(&packet->bits, packet->data, packet->size);
    if (ret < 0) {
        *status = (uint32_t)ret;
        return true;
    }
    FFViveH26xBits bits = ff_vive_h26x_bits(&packet->bits);
    return vive_dovi_emdf(bits.data, bits.bytes, bits.end, bits.limit, job, status);
}

DVR(align, uint64_t job, uint64_t size, uint64_t pos, uint64_t *status, uint64_t *next)
{
    DoviPacket *packet = dvr(job);
    DOVIContext *s = packet->ctx;
    FFViveH26xBits bits = ff_vive_h26x_bits(&packet->bits);
    av_fast_padded_malloc(&s->rpu_buf, &s->rpu_buf_sz, size);
    if (!s->rpu_buf) {
        *status = (uint32_t)AVERROR(ENOMEM);
        *next = pos;
        return true;
    }
    packet->data = s->rpu_buf;
    packet->size = size;
    *status = 0;
    return vive_dovi_copy_payload(bits.data, bits.bytes, s->rpu_buf, size, pos, bits.limit, next);
}

DVR(payload, uint64_t job, uint64_t profile, uint64_t compression, uint64_t errors, uint64_t *status)
{
    DoviPacket *packet = dvr(job);
    int ret = init_get_bits8(&packet->bits, packet->data, packet->size);
    if (ret < 0) {
        *status = (uint32_t)ret;
        return true;
    }
    FFViveH26xBits bits = ff_vive_h26x_bits(&packet->bits);
    return vive_dovi_body(bits.data, bits.bytes, bits.end, bits.limit, job,
                          profile, compression, errors, status);
}

DVR(header, uint64_t job, uint64_t type, uint64_t format, uint64_t profile, uint64_t level)
{
    AVDOVIRpuDataHeader *hdr = &dvr(job)->ctx->header;
    hdr->rpu_type = type;
    hdr->rpu_format = format;
    hdr->vdr_rpu_profile = profile;
    hdr->vdr_rpu_level = level;
    return true;
}

DVR(coeff, uint64_t job, uint64_t chroma, uint64_t type)
{
    AVDOVIRpuDataHeader *hdr = &dvr(job)->ctx->header;
    hdr->chroma_resampling_explicit_filter_flag = chroma;
    hdr->coef_data_type = type;
    return true;
}

DVR(denom, uint64_t job, uint64_t shift)
{
    dvr(job)->ctx->header.coef_log2_denom = shift;
    return true;
}

DVR(range, uint64_t job, uint64_t normalized, uint64_t full)
{
    AVDOVIRpuDataHeader *hdr = &dvr(job)->ctx->header;
    hdr->vdr_rpu_normalized_idc = normalized;
    hdr->bl_video_full_range_flag = full;
    return true;
}

DVR(depth, uint64_t job, uint64_t base, uint64_t enhancement, uint64_t mapping_low,
    uint64_t mapping_high, uint64_t vdr)
{
    AVDOVIRpuDataHeader *hdr = &dvr(job)->ctx->header;
    hdr->bl_bit_depth = base;
    hdr->el_bit_depth = enhancement;
    hdr->ext_mapping_idc_0_4 = mapping_low;
    hdr->ext_mapping_idc_5_7 = mapping_high;
    hdr->vdr_bit_depth = vdr;
    return true;
}

DVR(sampling, uint64_t job, uint64_t spatial, uint64_t enhancement, uint64_t disable)
{
    AVDOVIRpuDataHeader *hdr = &dvr(job)->ctx->header;
    hdr->spatial_resampling_filter_flag = spatial;
    hdr->el_spatial_resampling_filter_flag = enhancement;
    hdr->disable_residual_flag = disable;
    return true;
}

DVR(guess, uint64_t job, uint64_t *profile)
{
    *profile = ff_dovi_guess_profile_hevc(&dvr(job)->ctx->header);
    return true;
}

DVR(mapping, uint64_t job, uint64_t pos, uint64_t previous, uint64_t nlq,
    uint64_t *status, uint64_t *next)
{
    DoviPacket *packet = dvr(job);
    ff_vive_h26x_at(&packet->bits, pos);
    bool ok = vive_dovi_mapping((uintptr_t)packet->ctx, (uintptr_t)&packet->bits, previous, nlq, status);
    *next = get_bits_count(&packet->bits);
    return ok;
}

DVR(crc, uint64_t job, uint64_t size, uint64_t *crc)
{
    *crc = av_bswap32(av_crc(av_crc_get_table(AV_CRC_32_IEEE), -1, dvr(job)->data, size));
    return true;
}

DVR(bad_container, uint64_t job, uint64_t field, uint64_t value)
{
    static const char *const forms[] = {
        "RPU validation failed: 25 <= rpu[0] = %d <= 25\n",
        "RPU validation failed: header_magic <= emdf_header = %d <= header_magic\n",
        "RPU validation failed: 6 <= emdf_payload_size = %d <= 512\n",
        "RPU validation failed: 0x400 <= emdf_protection = %d <= 0x400\n",
    };
    av_log(dvr(job)->ctx->logctx, AV_LOG_ERROR, forms[field], (int)value);
    return true;
}

DVR(bad_header, uint64_t job, uint64_t field, uint64_t value)
{
    static const char *const forms[] = {
        "RPU validation failed: RPU_COEFF_FIXED <= hdr->coef_data_type = %d <= RPU_COEFF_FLOAT\n",
        "RPU validation failed: 13 <= hdr->coef_log2_denom = %d <= 32\n",
        "RPU validation failed: 0 <= bl_bit_depth_minus8 = %d <= 8\n",
        "RPU validation failed: 0 <= el_bit_depth_minus8 = %d <= 8\n",
        "RPU validation failed: 0 <= ext_mapping_idc = %d <= 0xFF\n",
        "RPU validation failed: 0 <= vdr_bit_depth_minus8 = %d <= 8\n",
    };
    av_log(dvr(job)->ctx->logctx, AV_LOG_ERROR, forms[field], (int)value);
    return true;
}

DVR(notice, uint64_t job, uint64_t reason, uint64_t arg)
{
    void *log = dvr(job)->ctx->logctx;
    switch (reason) {
    case 0: av_log(log, AV_LOG_WARNING, "Unrecognized RPU type %"PRIu8", ignoring\n", (uint8_t)arg); break;
    case 1: avpriv_request_sample(log, "Unsupported RPU format 0x%x\n", (unsigned)arg); break;
    case 2: avpriv_request_sample(log, "Missing RPU VDR sequence info\n"); break;
    case 3: av_log(log, AV_LOG_ERROR, "Dynamic metadata compression is not yet implemented"); break;
    case 4: av_log(log, AV_LOG_ERROR, "Nonzero DM metadata compression method but no DM metadata present"); break;
    case 5: av_log(log, AV_LOG_ERROR, "Profile 5 RPUs should not use NLQ\n"); break;
    case 6: av_log(log, AV_LOG_ERROR, "Profile %d RPUs should not use metadata compression.", (int)arg); break;
    case 7: av_log(log, AV_LOG_ERROR, "Uncompressed RPUs should not have use_prev_vdr_rpu=1\n"); break;
    case 8: av_log(log, AV_LOG_ERROR, "Uncompressed RPUs should not use dm_compression=%d\n", (int)arg); break;
    case 9: avpriv_request_sample(log, "Unexpected RPU format"); break;
    case 10: av_log(log, AV_LOG_ERROR, "RPU CRC mismatch: %X\n", (unsigned)arg); break;
    }
    return true;
}

int ff_dovi_rpu_parse(DOVIContext *s, const uint8_t *rpu, size_t size, int err_recognition)
{
    DoviPacket packet = {.ctx = s, .data = rpu, .size = size};
    uint64_t status;
    return vive_dovi_packet((uintptr_t)&packet, size, s->cfg.dv_profile,
                            s->cfg.dv_md_compression, (uint32_t)err_recognition, &status)
        ? (int)(int32_t)status : AVERROR_INVALIDDATA;
}
#undef DVR
#endif
