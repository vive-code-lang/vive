/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vorbis_parser_checked.h"
#include "vorbis_span.h"
#include "libavutil/avassert.h"

static int parse_id_header(AVVorbisParseContext *s, const uint8_t *data, int size)
{
    static const char *const errors[] = {
        NULL, "Id header is too short", "Wrong packet type in Id header",
        "Invalid packet signature in Id header", "Invalid framing bit in Id header"
    };
    uint64_t error, small, large;
    av_assert0(vive_vp_ident(data, size, &error, &small, &large));
    if (error) {
        av_log(s, AV_LOG_ERROR, "%s\n", errors[error]);
        return AVERROR_INVALIDDATA;
    }
    s->blocksize[0] = small;
    s->blocksize[1] = large;
    return 0;
}

static int parse_setup_header(AVVorbisParseContext *s, const uint8_t *data, int size)
{
    static const char *const errors[] = {
        NULL, "Setup header is too short", "Wrong packet type in Setup header",
        "Invalid packet signature in Setup header", "Invalid Setup header"
    };
    uint64_t error, count, mask, prev;
    av_assert0(vive_vp_modes(data, size, VORBIS_WRITE(s->mode_blocksize, 64),
                             HAVE_BIGENDIAN, &error, &count, &mask, &prev));
    if (count > 2)
        avpriv_request_sample(s, "%d modes (either a false positive or a sample from an unknown encoder)", (int)count);
    if (error) {
        if (error == 5) av_log(s, AV_LOG_ERROR, "Unsupported mode count: %d\n", (int)count);
        else av_log(s, AV_LOG_ERROR, "%s\n", errors[error]);
        return AVERROR_INVALIDDATA;
    }
    s->mode_count = count;
    s->mode_mask = mask;
    s->prev_mask = prev;
    return 0;
}

int av_vorbis_parse_frame_flags(AVVorbisParseContext *s, const uint8_t *data, int size, int *flags)
{
    uint64_t error, duration, current, flag;
    if (!s->valid_extradata || size <= 0)
        return 0;
    av_assert0(vive_vp_duration(VORBIS_READ(s->mode_blocksize, 64), HAVE_BIGENDIAN,
                                s->mode_count, s->mode_mask, s->prev_mask, s->blocksize[0],
                                s->blocksize[1], s->previous_blocksize, data[0], !!flags,
                                &error, &duration, &current, &flag));
    if (error == 3)
        av_log(s, AV_LOG_VERBOSE, "Ignoring packet with unknown type %u\n", data[0]);
    else if (error) {
        av_log(s, AV_LOG_ERROR, error == 1 ? "Invalid packet\n" : "Invalid mode in packet\n");
        return AVERROR_INVALIDDATA;
    }
    if (flag) *flags |= flag;
    s->previous_blocksize = current;
    return duration;
}
