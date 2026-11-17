/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg H.264 SEI, Copyright (c) 2003 Michael Niedermayer.
 */
#include <vive_avc_sei.h>

typedef struct AvcSeiMessage {
    H264SEIContext *h;
    const H264ParamSets *ps;
    void *logctx;
    const uint8_t *src;
    GetByteContext bytes;
    GetBitContext bits;
} AvcSeiMessage;

typedef struct AvcSeiTiming {
    H264SEIPictureTiming *h;
    void *logctx;
    GetBitContext bits;
} AvcSeiTiming;

static AvcSeiMessage *message_job(uint64_t job) { return (AvcSeiMessage *)(uintptr_t)job; }
static AvcSeiTiming *timing_job(uint64_t job) { return (AvcSeiTiming *)(uintptr_t)job; }

bool ff_vive_avs_begin(uint64_t job, uint64_t at, uint64_t size, uint64_t *status)
{
    AvcSeiMessage *j = message_job(job);
    const uint8_t *payload = j->src + at;
    bytestream2_init(&j->bytes, payload, size);
    *status = init_get_bits8(&j->bits, payload, size);
    return true;
}

bool ff_vive_avs_bits(uint64_t job, uint64_t width, uint64_t *value)
{
    *value = get_bits_long(&message_job(job)->bits, width);
    return true;
}

bool ff_vive_avs_skip(uint64_t job, uint64_t width)
{
    skip_bits(&message_job(job)->bits, width);
    return true;
}

bool ff_vive_avs_ue(uint64_t job, uint64_t wide, uint64_t *value)
{
    GetBitContext *gb = &message_job(job)->bits;
    *value = wide ? get_ue_golomb_long(gb) : get_ue_golomb_31(gb);
    return true;
}

bool ff_vive_avs_left(uint64_t job, uint64_t *count)
{
    *count = get_bits_left(&message_job(job)->bits);
    return true;
}

bool ff_vive_avs_common(uint64_t job, uint64_t kind, uint64_t *status)
{
    AvcSeiMessage *j = message_job(job);
    *status = ff_h2645_sei_message_decode(&j->h->common, kind, AV_CODEC_ID_H264,
                                          &j->bits, &j->bytes, j->logctx);
    return true;
}

bool ff_vive_avs_log(uint64_t job, uint64_t event, uint64_t a, uint64_t b, uint64_t c)
{
    void *log = message_job(job)->logctx;
    switch (event) {
    case 0: av_log(log, AV_LOG_ERROR, "Picture timing SEI payload too large\n"); break;
    case 1: av_log(log, AV_LOG_ERROR, "recovery_frame_cnt %u is out of range\n", (unsigned)a); break;
    case 2: av_log(log, AV_LOG_ERROR, "non-existing SPS %d referenced in buffering period\n", (int)a); break;
    case 3: av_log(log, AV_LOG_DEBUG, "unknown SEI type %d\n", (int)a); break;
    case 4: av_log(log, AV_LOG_ERROR, "SEI type %d size %d truncated at %d\n", (int)a, (int)b, (int)c); break;
    case 5: av_log(log, AV_LOG_WARNING, "SEI type %d overread by %d bits\n", (int)a, (int)b); break;
    }
    return true;
}

bool ff_vive_avs_save_payload(uint64_t job, uint64_t size)
{
    AvcSeiMessage *j = message_job(job);
    bytestream2_get_bufferu(&j->bytes, j->h->picture_timing.payload, size);
    j->h->picture_timing.payload_size_bytes = size;
    j->h->picture_timing.present = 1;
    return true;
}

bool ff_vive_avs_recovery(uint64_t job, uint64_t count)
{
    message_job(job)->h->recovery_point.recovery_frame_cnt = count;
    return true;
}

bool ff_vive_avs_sps(uint64_t job, uint64_t id, uint64_t *nal, uint64_t *vcl, uint64_t *count, uint64_t *width)
{
    const SPS *sps = message_job(job)->ps->sps_list[id];
    if (!sps)
        return false;
    *nal = sps->nal_hrd_parameters_present_flag;
    *vcl = sps->vcl_hrd_parameters_present_flag;
    *count = sps->cpb_cnt;
    *width = sps->initial_cpb_removal_delay_length;
    return true;
}

bool ff_vive_avs_delay(uint64_t job, uint64_t i, uint64_t value)
{
    message_job(job)->h->buffering_period.initial_cpb_removal_delay[i] = value;
    return true;
}

bool ff_vive_avs_buffer_present(uint64_t job)
{
    message_job(job)->h->buffering_period.present = 1;
    return true;
}

#define AVC_GREEN_FIELD(name, field) \
bool ff_vive_avs_##name(uint64_t job, uint64_t value) \
{ message_job(job)->h->green_metadata.field = value; return true; }

AVC_GREEN_FIELD(green_type, green_metadata_type)
AVC_GREEN_FIELD(period, period_type)
AVC_GREEN_FIELD(seconds, num_seconds)
AVC_GREEN_FIELD(pictures, num_pictures)
#undef AVC_GREEN_FIELD

bool ff_vive_avs_percent(uint64_t job, uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    H264SEIGreenMetaData *g = &message_job(job)->h->green_metadata;
    g->percent_non_zero_macroblocks = a;
    g->percent_intra_coded_macroblocks = b;
    g->percent_six_tap_filtering = c;
    g->percent_alpha_point_deblocking_instance = d;
    return true;
}

bool ff_vive_avs_metric(uint64_t job, uint64_t kind, uint64_t value)
{
    H264SEIGreenMetaData *g = &message_job(job)->h->green_metadata;
    g->xsd_metric_type = kind;
    g->xsd_metric_value = value;
    return true;
}

bool ff_vive_avs_reset(uint64_t job, uint64_t neg, uint64_t zero)
{
    H264SEIContext *h = (H264SEIContext *)(uintptr_t)job;
    h->recovery_point.recovery_frame_cnt = neg;
    h->picture_timing.dpb_output_delay = zero;
    h->picture_timing.cpb_removal_delay = neg;
    h->picture_timing.present = zero;
    h->buffering_period.present = zero;
    h->common.frame_packing.present = zero;
    h->common.display_orientation.present = zero;
    h->common.afd.present = zero;
    return true;
}

bool ff_vive_avs_drop_common(uint64_t job)
{
    H264SEIContext *h = (H264SEIContext *)(uintptr_t)job;
    ff_h2645_sei_reset(&h->common);
    return true;
}

bool ff_vive_avs_tbits(uint64_t job, uint64_t width, uint64_t *value)
{
    *value = get_bits_long(&timing_job(job)->bits, width);
    return true;
}

bool ff_vive_avs_tskip(uint64_t job, uint64_t width)
{
    skip_bits(&timing_job(job)->bits, width);
    return true;
}

bool ff_vive_avs_cpb_dpb(uint64_t job, uint64_t cpb, uint64_t dpb)
{
    H264SEIPictureTiming *h = timing_job(job)->h;
    h->cpb_removal_delay = cpb;
    h->dpb_output_delay = dpb;
    return true;
}

bool ff_vive_avs_picture(uint64_t job, uint64_t picture, uint64_t mask)
{
    H264SEIPictureTiming *h = timing_job(job)->h;
    h->pic_struct = picture;
    h->ct_type = mask;
    return true;
}

bool ff_vive_avs_num_clock(uint64_t job, uint64_t count)
{
    timing_job(job)->h->timecode_cnt = count;
    return true;
}

bool ff_vive_avs_old_drop(uint64_t job, uint64_t index, uint64_t *value)
{
    *value = timing_job(job)->h->timecode[index].dropframe;
    return true;
}

bool ff_vive_avs_clock(uint64_t job, uint64_t index, uint64_t frame, uint64_t seconds,
                       uint64_t minutes, uint64_t hours, uint64_t full, uint64_t dropframe)
{
    H264SEITimeCode *tc = &timing_job(job)->h->timecode[index];
    tc->frame = frame;
    tc->seconds = seconds;
    tc->minutes = minutes;
    tc->hours = hours;
    tc->full = full;
    tc->dropframe = dropframe;
    return true;
}

bool ff_vive_avs_debug(uint64_t job, uint64_t mask, uint64_t picture)
{
    av_log(timing_job(job)->logctx, AV_LOG_DEBUG, "ct_type:%X pic_struct:%d\n", (unsigned)mask, (int)picture);
    return true;
}

void ff_h264_sei_uninit(H264SEIContext *h)
{
    vive_avc_sei_reset((uintptr_t)h);
}

int ff_h264_sei_process_picture_timing(H264SEIPictureTiming *h, const SPS *sps, void *logctx)
{
    AvcSeiTiming j = { .h = h, .logctx = logctx };
    uint64_t status;
    int ret = init_get_bits8(&j.bits, h->payload, h->payload_size_bytes);
    av_assert1(ret >= 0);
    (void)ret;
    if (!vive_avc_sei_timing((uintptr_t)&j, sps->nal_hrd_parameters_present_flag || sps->vcl_hrd_parameters_present_flag,
                             sps->cpb_removal_delay_length, sps->dpb_output_delay_length, sps->pic_struct_present_flag,
                             sps->time_offset_length, AVERROR_INVALIDDATA, &status))
        return AVERROR_BUG;
    return (int)status;
}

int ff_h264_sei_decode(H264SEIContext *h, GetBitContext *gb, const H264ParamSets *ps, void *logctx)
{
    GetByteContext bytes;
    uint64_t status;
    av_assert1(get_bits_count(gb) % 8 == 0);
    bytestream2_init(&bytes, gb->buffer + get_bits_count(gb) / 8, get_bits_left(gb) / 8);
    AvcSeiMessage j = { .h = h, .ps = ps, .logctx = logctx, .src = bytes.buffer };
    if (!vive_avc_sei_decode(bytes.buffer, bytestream2_get_bytes_left(&bytes), (uintptr_t)&j,
                             sizeof(h->picture_timing.payload), AVERROR_INVALIDDATA, AVERROR_PS_NOT_FOUND, &status))
        return AVERROR_BUG;
    return (int)status;
}

const char *ff_h264_sei_stereo_mode(const H2645SEIFramePacking *h)
{
    static const char *const names[] = {
        "checkerboard_lr", "checkerboard_rl", "col_interleaved_lr", "col_interleaved_rl",
        "row_interleaved_lr", "row_interleaved_rl", "left_right", "right_left",
        "top_bottom", "bottom_top", "block_lr", "block_rl", "mono", NULL
    };
    uint64_t index;
    return vive_avc_sei_stereo(h->arrangement_cancel_flag, h->arrangement_type,
                               h->content_interpretation_type, &index) ? names[index] : NULL;
}
