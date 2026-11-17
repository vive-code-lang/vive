/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "showinfo.h"
#include "libavutil/intfloat.h"

typedef struct ShowCall {
    AVFilterLink *link;
    AVFrame *frame;
    AVFrameSideData *side;
} ShowCall;

static ShowCall *show_call(uint64_t job)
{
    return (ShowCall *)(uintptr_t)job;
}

bool vash_message(uint64_t job, uint64_t warning, const uint8_t *text, size_t len)
{
    av_log(show_call(job)->link->dst, warning ? AV_LOG_WARNING : AV_LOG_INFO, "%.*s", (int)len, text);
    return true;
}

bool vash_reserve(uint64_t job, uint64_t count)
{
    AShowInfoContext *s = show_call(job)->link->dst->priv;
    void *tmp = av_realloc_array(s->plane_checksums, count, sizeof(*s->plane_checksums));
    if (!tmp)
        return false;
    s->plane_checksums = tmp;
    return true;
}

bool vash_plane(uint64_t job, uint64_t index, uint64_t length, uint64_t *sum)
{
    ShowCall *call = show_call(job);
    AShowInfoContext *s = call->link->dst->priv;
    if (!vive_ashowinfo_checksum(call->frame->extended_data[index], length, sum))
        return false;
    s->plane_checksums[index] = (uint32_t)*sum;
    return true;
}

bool vash_header(uint64_t job, uint64_t total)
{
    ShowCall *call = show_call(job);
    AVFrame *buf = call->frame;
    AVFilterLink *link = call->link;
    char layout[128];
    av_channel_layout_describe(&buf->ch_layout, layout, sizeof(layout));
    av_log(link->dst, AV_LOG_INFO, "n:%"PRId64" pts:%s pts_time:%s "
           "fmt:%s channels:%d chlayout:%s rate:%d nb_samples:%d checksum:%08"PRIX32" ",
           ff_filter_link(link)->frame_count_out, av_ts2str(buf->pts), av_ts2timestr(buf->pts, &link->time_base),
           av_get_sample_fmt_name(buf->format), buf->ch_layout.nb_channels, layout,
           buf->sample_rate, buf->nb_samples, (uint32_t)total);
    return true;
}

bool vash_print_plane(uint64_t job, uint64_t index)
{
    AVFilterContext *ctx = show_call(job)->link->dst;
    const AShowInfoContext *s = ctx->priv;
    av_log(ctx, AV_LOG_INFO, "%08"PRIX32" ", s->plane_checksums[index]);
    return true;
}

bool vash_side(uint64_t job, uint64_t index, uint64_t *kind, uint64_t *size, uint64_t *minimum)
{
    ShowCall *call = show_call(job);
    AVFrameSideData *sd = call->frame->side_data[index];
    call->side = sd;
    *size = sd->size;
    switch (sd->type) {
    case AV_FRAME_DATA_MATRIXENCODING:     *kind = 1; *minimum = sizeof(enum AVMatrixEncoding);   break;
    case AV_FRAME_DATA_DOWNMIX_INFO:       *kind = 2; *minimum = sizeof(AVDownmixInfo);           break;
    case AV_FRAME_DATA_REPLAYGAIN:          *kind = 3; *minimum = sizeof(AVReplayGain);            break;
    case AV_FRAME_DATA_AUDIO_SERVICE_TYPE: *kind = 4; *minimum = sizeof(enum AVAudioServiceType); break;
    default:                               *kind = 0; *minimum = 0;                              break;
    }
    return true;
}

bool vash_enum(uint64_t job, uint64_t *value)
{
    const AVFrameSideData *sd = show_call(job)->side;
    switch (sd->type) {
    case AV_FRAME_DATA_MATRIXENCODING: *value = *(enum AVMatrixEncoding *)sd->data; break;
    case AV_FRAME_DATA_DOWNMIX_INFO:   *value = ((AVDownmixInfo *)sd->data)->preferred_downmix_type; break;
    default:                           *value = *(enum AVAudioServiceType *)sd->data; break;
    }
    return true;
}

bool vash_levels(uint64_t job)
{
    ShowCall *call = show_call(job);
    const AVDownmixInfo *di = (AVDownmixInfo *)call->side->data;
    av_log(call->link->dst, AV_LOG_INFO, " Mix levels: center %f (%f ltrt) - "
           "surround %f (%f ltrt) - lfe %f", di->center_mix_level, di->center_mix_level_ltrt,
           di->surround_mix_level, di->surround_mix_level_ltrt, di->lfe_mix_level);
    return true;
}

bool vash_gains(uint64_t job, uint64_t *track, uint64_t *peak, uint64_t *album, uint64_t *maximum)
{
    const AVReplayGain *rg = (AVReplayGain *)show_call(job)->side->data;
    *track = (uint64_t)(int64_t)rg->track_gain;
    *peak = rg->track_peak;
    *album = (uint64_t)(int64_t)rg->album_gain;
    *maximum = rg->album_peak;
    return true;
}

bool vash_decimal(uint64_t job, uint64_t bits)
{
    av_log(show_call(job)->link->dst, AV_LOG_INFO, "%f", av_int2float((uint32_t)bits));
    return true;
}

bool vash_unknown(uint64_t job)
{
    ShowCall *call = show_call(job);
    av_log(call->link->dst, AV_LOG_INFO, "unknown side data type: %d, size %zu bytes",
           call->side->type, call->side->size);
    return true;
}

bool vash_forward(uint64_t job, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(show_call(job)->link->dst->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}

bool vash_free(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

static int filter_frame(AVFilterLink *link, AVFrame *buf)
{
    ShowCall call = { .link = link, .frame = buf };
    uint64_t status;
    if (!vive_ashowinfo_frame((uintptr_t)&call, (uintptr_t)buf, buf->nb_samples,
                              link->ch_layout.nb_channels, av_get_bytes_per_sample(buf->format),
                              av_sample_fmt_is_planar(buf->format), buf->nb_side_data,
                              AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
