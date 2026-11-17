/* SPDX-License-Identifier: LGPL-2.1-or-later */

#include "libavutil/intreadwrite.h"

#include "demux_abi.h"

#include "close_host.h"

static void free_stream(AVFormatContext *s, int i)
{
    vive_ogg_close_stream((uintptr_t)s, i);
}

#include "save_host.h"

#include "snapshot_host.h"

static int ogg_save(AVFormatContext *s)
{
    uint64_t status;
    return vive_ogg_snapshot_save((uintptr_t)s, &status) ? (int64_t)status : AVERROR_BUG;
}

static int ogg_restore(AVFormatContext *s)
{
    return vive_ogg_snapshot_restore((uintptr_t)s) ? 0 : AVERROR_BUG;
}

#include "reset_host.h"

static int ogg_reset(AVFormatContext *s)
{
    return vive_ogg_reset_streams((uintptr_t)s) ? 0 : AVERROR_BUG;
}

#include "streams_host.h"

static const struct ogg_codec *ogg_find_codec(uint8_t *buf, int size)
{
    uint64_t index;
    size_t count = FF_ARRAY_ELEMS(ogg_codecs) - 1;
    if (size < 0)
        return NULL;
    if (!vive_ogg_codec_lookup(buf, size, (uintptr_t)ogg_codecs, count, &index))
        return NULL;
    return ogg_codecs[index];
}

static int ogg_replace_stream(AVFormatContext *s, uint32_t serial, char *magic, int page_size,
                              int probing)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os;
    const struct ogg_codec *codec;
    uint64_t issue, clock, flags, trim, pending;
    os = &ogg->streams[0];
    codec = ogg_find_codec(magic, page_size);
    if (!vive_ogg_stream_replace(!!codec, os->codec == codec, probing,
                                 &issue, &clock, &flags, &trim, &pending))
        return AVERROR_INVALIDDATA;
    if (issue == 1) {
        av_log(s, AV_LOG_ERROR, "Cannot identify new stream\n");
        return AVERROR_INVALIDDATA;
    }
    if (issue == 2)
        return AVERROR(EINVAL);
    os->serial = serial;
    os->codec = codec;
    os->lastpts = os->lastdts = clock;
    os->flags = flags;
    os->start_trimming = os->end_trimming = trim;
    os->replace = pending;
    return 0;
}

#include "track_host.h"

static int ogg_new_stream(AVFormatContext *s, uint32_t serial)
{
    uint64_t status;
    if (!vive_ogg_track_create((uintptr_t)s, serial, DECODER_BUFFER_SIZE,
                               AV_INPUT_BUFFER_PADDING_SIZE, AVERROR(ENOMEM),
                               AVERROR_BUG, &status))
        return AVERROR_INVALIDDATA;
    return (int64_t)status;
}

#include "intake_host.h"

#include "wire_host.h"

#include "body_host.h"

static int ogg_read_page(AVFormatContext *s, int *sid, int probing)
{
    struct ogg *ogg = s->priv_data;
    AVIOContext *bc = s->pb;
    struct ogg_stream *os;
    uint8_t segments[255];
    int flags, nsegs, idx;
    int64_t version, page_pos, start_pos;
    uint32_t serial, crc;
    uint64_t gp, size, last_complete;

    uint64_t capture_status;
    if (!vive_ogg_capture_read((uintptr_t)s, AVERROR_EOF, AVERROR_INVALIDDATA, &capture_status))
        return AVERROR_INVALIDDATA;
    if ((int64_t)capture_status < 0)
        return (int64_t)capture_status;

    OggWire wire = { .input = bc, .segments = segments };
    uint64_t status, wire_start, wire_crc, segments_count, wire_position;
    if (!vive_ogg_wire_read((uintptr_t)&wire, sizeof(segments), AVERROR_EOF,
                            &status, &wire_start, &wire_crc, &segments_count, &wire_position))
        return AVERROR_INVALIDDATA;
    if ((int64_t)status < 0)
        return (int64_t)status;
    start_pos = wire_start;
    version   = wire.version;
    flags     = wire.flags;
    gp        = wire.granule;
    serial    = wire.serial;
    crc       = wire_crc;
    nsegs     = segments_count;
    page_pos  = wire_position;

#if CONFIG_LIBVIVE_OGGLACING
    if (!vive_ogg_lace_table(segments, nsegs, &size, &last_complete))
#else
    if (!vive_ogg_demux_lace_table(segments, nsegs, &size, &last_complete))
#endif
        return AVERROR_INVALIDDATA;

    uint64_t index, seen;
    if (!vive_ogg_stream_scan((const uint8_t *)ogg->streams,
                              (size_t)ogg->nstreams * sizeof(*ogg->streams),
                              ogg->nstreams, sizeof(*ogg->streams),
                              offsetof(struct ogg_stream, serial), offsetof(struct ogg_stream, got_data),
                              HAVE_BIGENDIAN, serial, &index, &seen))
        return AVERROR_INVALIDDATA;
    idx = index == ogg->nstreams ? -1 : (int)index;
    OggPageBody job = { s, bc, serial, probing, start_pos };
    uint64_t code, index_out;
    if (!vive_ogg_body_read((uintptr_t)&job, idx, size, version, crc, seen,
                            AV_INPUT_BUFFER_PADDING_SIZE, AVERROR(ENOMEM),
                            AVERROR_EOF, AVERROR_INVALIDDATA, &code, &index_out))
        return AVERROR_INVALIDDATA;
    if ((int64_t)code < 0)
        return (int64_t)code;
    idx = (int64_t)index_out;
    if (idx < 0) {
        *sid = -1;
        return 0;
    }
    os = &ogg->streams[idx];
    ogg->page_pos = page_pos;
    os->page_pos  = page_pos;
#if CONFIG_LIBVIVE_OGGLACING
    os->last_complete = last_complete;
#endif
    uint64_t used, data, segment_index, start, extent, sync;
    if (!vive_ogg_page_install(segments, nsegs, os->segments, sizeof(os->segments),
                               os->buf, (size_t)os->bufsize + AV_INPUT_BUFFER_PADDING_SIZE,
                               os->bufpos, size, AV_INPUT_BUFFER_PADDING_SIZE, flags,
                               os->incomplete, os->pstart, os->psize, os->sync_pos, page_pos,
                               &used, &data, &segment_index, &start, &extent, &sync))
        return AVERROR_INVALIDDATA;
    os->nsegs    = nsegs;
    os->segp     = segment_index;
    os->got_data = data;
    os->bufpos   = used;
    os->granule  = gp;
    os->flags    = flags;
    os->pstart   = start;
    os->psize    = extent;
    os->sync_pos = sync;
    /* This function is always called with sid != NULL */
    *sid = idx;

    return 0;
}

#include "transition_host.h"

#include "assembly_host.h"

#include "tail_host.h"

static int ogg_packet(AVFormatContext *s, int *sid, int *dstart, int *dsize,
                      int64_t *fpos)
{
    struct ogg *ogg = s->priv_data;
    int idx, ret;
    struct ogg_stream *os;
    int segp     = 0, psize = 0;

    av_log(s, AV_LOG_TRACE, "ogg_packet: curidx=%i\n", ogg->curidx);
    if (sid)
        *sid = -1;

    OggAssembly job = { s };
    uint64_t status, track, segment, previous;
    if (!vive_ogg_assembly_scan((uintptr_t)&job, ogg->curidx, AVERROR_INVALIDDATA,
                                &status, &track, &segment, &previous))
        return AVERROR_INVALIDDATA;
    if ((int64_t)status <= 0)
        return (int64_t)status;
    idx = track;
    segp = segment;
    psize = previous;
    os = job.stream;


    OggPacketTail packet = { { s, os, idx }, sid, dstart, dsize, fpos };
    uint64_t reply;
    ret = vive_ogg_tail_run((uintptr_t)&packet, idx, segp, (uint32_t)psize, AVERROR_INVALIDDATA, &reply)
          ? (int64_t)reply : AVERROR_INVALIDDATA;
    return ret;
}

#include "clock_host.h"

static int ogg_get_length(AVFormatContext *s)
{
    uint64_t status;
    return vive_ogg_duration_read((uintptr_t)s, s->pb->seekable & AVIO_SEEKABLE_NORMAL,
                                  s->duration, AVERROR_INVALIDDATA, &status)
           ? (int64_t)status : AVERROR_INVALIDDATA;
}

#include "length_host.h"

static int ogg_read_close(AVFormatContext *s)
{
    return vive_ogg_close_tracks((uintptr_t)s) ? 0 : AVERROR_BUG;
}

#include "headers_host.h"

static int ogg_read_header(AVFormatContext *s)
{
    uint64_t status;
    return vive_ogg_header_read((uintptr_t)s, &status) ? (int64_t)status : AVERROR_BUG;
}

#include "publication_host.h"

#include "delivery_host.h"

static int ogg_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    OggDelivery job = { .format = s, .packet = { .pkt = pkt } };
    uint64_t status;
    return vive_ogg_deliver_packet((uintptr_t)&job, AV_PKT_FLAG_KEY, &status)
           ? (int64_t)status : AVERROR_INVALIDDATA;
}

#include "timestamp_host.h"

static int64_t ogg_read_timestamp(AVFormatContext *s, int stream_index,
                                  int64_t *pos_arg, int64_t pos_limit)
{
    uint64_t timestamp;
    return vive_ogg_timestamp_read((uintptr_t)s, stream_index, (uintptr_t)pos_arg, pos_limit,
                                   OGG_FLAG_EOS, OGG_FLAG_BOS, &timestamp)
           ? (int64_t)timestamp : AV_NOPTS_VALUE;
}

#include "seek_host.h"

static int ogg_read_seek(AVFormatContext *s, int stream_index,
                         int64_t timestamp, int flags)
{
    const struct ogg *ogg = s->priv_data;
    uint64_t code;
    av_assert0(stream_index < ogg->nstreams);
    return vive_ogg_seek_run((uintptr_t)s, stream_index, timestamp, flags, AVSEEK_FLAG_ANY, &code)
           ? (int64_t)code : AVERROR_BUG;
}

static int ogg_probe(const AVProbeData *p)
{
    uint64_t accept;
    return vive_ogg_probe_header(p->buf, 6, &accept) && accept ? AVPROBE_SCORE_MAX : 0;
}
