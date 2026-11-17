/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_avcc.h>

typedef struct FFViveAVCC {
    AVIOContext *dest, *groups[3];
    const uint8_t *packet;
} FFViveAVCC;

static FFViveAVCC *avcc_job(uint64_t job)
{
    return (FFViveAVCC *)(uintptr_t)job;
}

bool ff_vive_avcc_open(uint64_t job, uint64_t i, uint64_t *status)
{
    *status = (int64_t)avio_open_dyn_buf(&avcc_job(job)->groups[i]);
    return true;
}

bool ff_vive_avcc_close(uint64_t job, uint64_t i)
{
    ffio_free_dyn_buf(&avcc_job(job)->groups[i]);
    return true;
}

bool ff_vive_avcc_append(uint64_t job, uint64_t i, uint64_t off, uint64_t n)
{
    FFViveAVCC *j = avcc_job(job);
    avio_wb16(j->groups[i], n);
    avio_write(j->groups[i], j->packet + off, n);
    return true;
}

bool ff_vive_avcc_group_size(uint64_t job, uint64_t i, uint64_t *size)
{
    uint8_t *data;
    *size = avio_get_dyn_buf(avcc_job(job)->groups[i], &data);
    return true;
}

bool ff_vive_avcc_group_byte(uint64_t job, uint64_t offset, uint64_t *value)
{
    uint8_t *data;
    avio_get_dyn_buf(avcc_job(job)->groups[0], &data);
    *value = data[offset];
    return true;
}

bool ff_vive_avcc_byte(uint64_t job, uint64_t value)
{
    avio_w8(avcc_job(job)->dest, value);
    return true;
}

bool ff_vive_avcc_write_group(uint64_t job, uint64_t i)
{
    FFViveAVCC *j = avcc_job(job);
    uint8_t *data;
    int size = avio_get_dyn_buf(j->groups[i], &data);
    avio_write(j->dest, data, size);
    return true;
}

bool ff_vive_avcc_parse_sps(uint64_t job, uint64_t *error, uint64_t *chroma, uint64_t *luma,
                            uint64_t *depth)
{
    FFViveAVCC *j = avcc_job(job);
    H264SPS seq = {0};
    uint8_t *data;
    int size = avio_get_dyn_buf(j->groups[0], &data);
    *error = (int64_t)ff_avc_decode_sps(&seq, data + 3, size - 3);
    *chroma = seq.chroma_format_idc;
    *luma = seq.bit_depth_luma;
    *depth = seq.bit_depth_chroma;
    return true;
}

int ff_isom_write_avcc(AVIOContext *out, const uint8_t *src, int len)
{
    uint64_t convert, status;
    FFViveAVCC j = { .dest = out };
    uint8_t *data;
    if (!vive_avcc_convert(src, FFMAX(len, 0), &convert))
        return AVERROR_INVALIDDATA;
    if (!convert) {
        avio_write(out, src, len);
        return 0;
    }
    int ret = ff_nal_parse_units_buf(src, &data, &len);
    if (ret < 0)
        return ret;
    j.packet = data;
    bool ok = vive_avcc_write_record(data, len, (uintptr_t)&j, (int64_t)AVERROR_INVALIDDATA, &status);
    av_free(data);
    return ok ? (int)status : AVERROR_INVALIDDATA;
}

int ff_avc_write_annexb_extradata(const uint8_t *in, uint8_t **buf, int *size)
{
    uint64_t needed, sps, pps;
    *buf = NULL;
    if (!vive_avcc_annexb_plan(in, FFMAX(*size, 0), &needed, &sps, &pps))
        return AVERROR_INVALIDDATA;
    if (!needed)
        return 0;
    uint8_t *out = av_mallocz(needed + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!out)
        return AVERROR(ENOMEM);
    if (!vive_avcc_annexb_write(in, *size, out, needed, sps, pps)) {
        av_free(out);
        return AVERROR_INVALIDDATA;
    }
    *buf = out;
    *size = needed;
    return 0;
}

int ff_avc_decode_sps(H264SPS *s, const uint8_t *buf, int len)
{
    uint32_t size;
    uint8_t *rbsp = ff_nal_unit_extract_rbsp(buf, len, &size, 0);
    GetBitContext bits;
    uint64_t fields, sar;
    if (!rbsp)
        return AVERROR(ENOMEM);
    int ret = init_get_bits8(&bits, rbsp, size);
    if (ret >= 0) {
        uint64_t cap = UNCHECKED_BITSTREAM_READER ? UINT64_MAX : (uint64_t)size * 8 + 8;
        if (vive_avcc_sps(rbsp, (size_t)size + AV_INPUT_BUFFER_PADDING_SIZE, cap, &fields, &sar)) {
            *s = (H264SPS){ .id = fields, .profile_idc = fields >> 8,
                .level_idc = fields >> 16, .constraint_set_flags = fields >> 24,
                .chroma_format_idc = fields >> 32, .bit_depth_luma = fields >> 40,
                .bit_depth_chroma = fields >> 48, .frame_mbs_only_flag = fields >> 56,
                .sar = { sar >> 16, sar & 65535 } };
        } else {
            ret = AVERROR_INVALIDDATA;
        }
    }
    av_free(rbsp);
    return ret;
}
