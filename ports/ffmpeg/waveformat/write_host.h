/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "write_abi.h"

typedef struct WaveFormatOutput {
    AVFormatContext *format;
    AVIOContext *pb;
    AVCodecParameters *par;
} WaveFormatOutput;

static WaveFormatOutput *wave_output(uint64_t handle) { return (WaveFormatOutput *)(uintptr_t)handle; }

bool ff_vive_wf_out_tell(uint64_t handle, uint64_t *position)
{
    *position = avio_tell(wave_output(handle)->pb);
    return true;
}

bool ff_vive_wf_out_fields(uint64_t handle, uint64_t *codec, uint64_t *tag, uint64_t *rate,
                           uint64_t *channels, uint64_t *align, uint64_t *bitrate,
                           uint64_t *requested, uint64_t *extra)
{
    const AVCodecParameters *p = wave_output(handle)->par;
    *codec = p->codec_id;
    *tag = p->codec_tag;
    *rate = p->sample_rate;
    *channels = p->ch_layout.nb_channels;
    *align = p->block_align;
    *bitrate = p->bit_rate;
    *requested = p->bits_per_coded_sample;
    *extra = p->extradata_size;
    return true;
}

bool ff_vive_wf_out_facts(uint64_t handle, uint64_t *frames, uint64_t *bits, uint64_t *native,
                          uint64_t *mask, uint64_t *relaxed)
{
    WaveFormatOutput *out = wave_output(handle);
    AVCodecParameters *p = out->par;
    *frames = av_get_audio_frame_duration2(p, p->block_align);
    *bits = av_get_bits_per_sample(p->codec_id);
    *native = p->ch_layout.order == AV_CHANNEL_ORDER_NATIVE;
    *mask = *native ? p->ch_layout.u.mask : 0;
    *relaxed = out->format->strict_std_compliance < FF_COMPLIANCE_NORMAL;
    return true;
}

bool ff_vive_wf_out_message(uint64_t handle, uint64_t reason, uint64_t requested, uint64_t stored)
{
    WaveFormatOutput *out = wave_output(handle);
    switch (reason) {
    case 0:
        av_log(out->format, AV_LOG_ERROR, "%s can only be written to WAVE with a constant frame size\n",
               avcodec_get_name(out->par->codec_id));
        break;
    case 1:
        av_log(out->format, AV_LOG_WARNING, "requested bits_per_coded_sample (%d) and actually stored (%d) differ\n",
               (int)requested, (int)stored);
        break;
    case 2:
        av_log(out->format, AV_LOG_ERROR, "ADTS is only supported with codec tag 0x1610\n");
        break;
    }
    return true;
}

bool ff_vive_wf_out8(uint64_t handle, uint64_t value)
{
    avio_w8(wave_output(handle)->pb, value);
    return true;
}

bool ff_vive_wf_out16(uint64_t handle, uint64_t value)
{
    avio_wl16(wave_output(handle)->pb, value);
    return true;
}

bool ff_vive_wf_out32(uint64_t handle, uint64_t value)
{
    avio_wl32(wave_output(handle)->pb, value);
    return true;
}

bool ff_vive_wf_out_guid(uint64_t handle)
{
    WaveFormatOutput *out = wave_output(handle);
    ff_put_guid(out->pb, ff_get_codec_guid(out->par->codec_id, ff_codec_wav_guids));
    return true;
}

bool ff_vive_wf_out_extra(uint64_t handle)
{
    WaveFormatOutput *out = wave_output(handle);
    avio_write(out->pb, out->par->extradata, out->par->extradata_size);
    return true;
}

bool ff_vive_wf_out_generated(uint64_t handle, const uint8_t *bytes, size_t length)
{
    avio_write(wave_output(handle)->pb, bytes, length);
    return true;
}

int ff_put_wav_header(AVFormatContext *s, AVIOContext *pb, AVCodecParameters *par, int flags)
{
    WaveFormatOutput out = { s, pb, par };
    uint8_t extra[22];
    uint64_t result;
    return vive_wavefmt_write_header((uintptr_t)&out, extra, sizeof(extra), flags, AVERROR(EINVAL), &result)
           ? (int)result : AVERROR_INVALIDDATA;
}
