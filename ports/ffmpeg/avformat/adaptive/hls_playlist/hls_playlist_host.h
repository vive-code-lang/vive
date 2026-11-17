/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "vive_hls_playlist.h"

typedef struct HLSWriteClock {
    double *epoch;
    struct tm local;
    char date[128], zone[128];
} HLSWriteClock;

bool ff_vive_hls_put(uint64_t io, const uint8_t *src, size_t size)
{
    avio_write((AVIOContext *)(uintptr_t)io, src, size);
    return true;
}

bool ff_vive_hls_string(uint64_t io, uint64_t ptr)
{
    avio_printf((AVIOContext *)(uintptr_t)io, "%s", (const char *)(uintptr_t)ptr);
    return true;
}

bool ff_vive_hls_nonempty(uint64_t ptr, uint64_t *present)
{
    const char *s = (const char *)(uintptr_t)ptr;
    *present = s && *s;
    return true;
}

bool ff_vive_hls_number(uint64_t io, uint64_t value, uint64_t width)
{
    avio_printf((AVIOContext *)(uintptr_t)io, "%0*"PRId64, (int)width, (int64_t)value);
    return true;
}

bool ff_vive_hls_real(uint64_t io, uint64_t bits)
{
    avio_printf((AVIOContext *)(uintptr_t)io, "%f", av_int2double(bits));
    return true;
}

bool ff_vive_hls_log_bandwidth(uint64_t io)
{
    av_log(NULL, AV_LOG_WARNING, "Bandwidth info not available, set audio and video bitrates\n");
    return true;
}

bool ff_vive_hls_log_sequence(uint64_t seq)
{
    av_log(NULL, AV_LOG_VERBOSE, "EXT-X-MEDIA-SEQUENCE:%"PRId64"\n", (int64_t)seq);
    return true;
}

bool ff_vive_hls_clock_fields(uint64_t ptr, uint64_t seconds, uint64_t *date_ok, uint64_t *zone_ok)
{
    HLSWriteClock *clock = (HLSWriteClock *)(uintptr_t)ptr;
    time_t t = seconds;
    struct tm *tm = localtime_r(&t, &clock->local);
    *date_ok = !!strftime(clock->date, sizeof(clock->date), "%Y-%m-%dT%H:%M:%S", tm);
    if (!*date_ok)
        av_log(NULL, AV_LOG_DEBUG, "strftime error in ff_hls_write_file_entry\n");
    *zone_ok = *date_ok && strftime(clock->zone, sizeof(clock->zone), "%z", tm) &&
               clock->zone[1] >= '0' && clock->zone[1] <= '2';
    return true;
}

bool ff_vive_hls_offset(uint64_t ptr, uint64_t seconds, uint64_t *wrong)
{
    HLSWriteClock *clock = (HLSWriteClock *)(uintptr_t)ptr;
    time_t t = seconds;
    struct tm utc;
    gmtime_r(&t, &utc);
    utc.tm_isdst = clock->local.tm_isdst;
    *wrong = mktime(&utc);
    return true;
}

bool ff_vive_hls_clock_text(uint64_t io, uint64_t ptr, uint64_t zone)
{
    HLSWriteClock *clock = (HLSWriteClock *)(uintptr_t)ptr;
    avio_printf((AVIOContext *)(uintptr_t)io, "%s", zone ? clock->zone : clock->date);
    return true;
}

bool ff_vive_hls_set_epoch(uint64_t ptr, uint64_t bits)
{
    HLSWriteClock *clock = (HLSWriteClock *)(uintptr_t)ptr;
    *clock->epoch = av_int2double(bits);
    return true;
}

void ff_hls_write_playlist_version(AVIOContext *out, int version)
{
    av_assert0(vive_hls_write_version((uintptr_t)out, version));
}

void ff_hls_write_audio_rendition(AVIOContext *out, const char *agroup, const char *filename,
                                  const char *language, int name_id, int is_default, int nb_channels)
{
    av_assert0(vive_hls_write_audio((uintptr_t)out, (uintptr_t)agroup, (uintptr_t)filename,
                                   (uintptr_t)language, name_id, is_default, nb_channels));
}

void ff_hls_write_subtitle_rendition(AVIOContext *out, const char *sgroup, const char *filename,
                                     const char *language, const char *sname, int name_id, int is_default)
{
    av_assert0(vive_hls_write_subtitle((uintptr_t)out, (uintptr_t)sgroup, (uintptr_t)filename,
                                      (uintptr_t)language, (uintptr_t)sname, name_id, is_default));
}

void ff_hls_write_stream_info(AVStream *st, AVIOContext *out, int bandwidth, int avg_bandwidth,
                              const char *filename, const char *agroup, const char *codecs,
                              const char *ccgroup, const char *sgroup)
{
    av_assert0(vive_hls_write_stream((uintptr_t)out, bandwidth, avg_bandwidth,
                                    st ? st->codecpar->width : 0, st ? st->codecpar->height : 0,
                                    (uintptr_t)filename, (uintptr_t)codecs, (uintptr_t)agroup,
                                    (uintptr_t)ccgroup, (uintptr_t)sgroup));
}

void ff_hls_write_playlist_header(AVIOContext *out, int version, int allowcache,
                                  int target_duration, int64_t sequence, uint32_t playlist_type, int iframe_mode)
{
    av_assert0(vive_hls_write_header((uintptr_t)out, version, allowcache, target_duration,
                                    sequence, playlist_type, iframe_mode));
}

void ff_hls_write_init_file(AVIOContext *out, const char *filename, int byterange_mode,
                            int64_t size, int64_t pos)
{
    av_assert0(vive_hls_write_init((uintptr_t)out, (uintptr_t)filename, byterange_mode, size, pos));
}

int ff_hls_write_file_entry(AVIOContext *out, int insert_discont, int byterange_mode, double duration,
                            int round_duration, int64_t size, int64_t pos, const char *baseurl,
                            const char *filename, double *prog_date_time, int64_t video_keyframe_size,
                            int64_t video_keyframe_pos, int iframe_mode)
{
    HLSWriteClock clock = { .epoch = prog_date_time };
    uint64_t status;
    av_assert0(vive_hls_write_entry((uintptr_t)out, insert_discont, byterange_mode, av_double2int(duration),
                                   round_duration, size, pos, (uintptr_t)baseurl, (uintptr_t)filename,
                                   prog_date_time ? (uintptr_t)&clock : 0,
                                   prog_date_time ? av_double2int(*prog_date_time) : 0,
                                   video_keyframe_size, video_keyframe_pos, iframe_mode,
                                   AVERROR(EINVAL), AVERROR_UNKNOWN, &status));
    return (int)status;
}

void ff_hls_write_end_list(AVIOContext *out)
{
    av_assert0(vive_hls_write_endlist((uintptr_t)out));
}
