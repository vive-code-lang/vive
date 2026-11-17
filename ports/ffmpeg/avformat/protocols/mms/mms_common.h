/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_mms.h>

bool ff_vive_mms_stream(uint64_t ref, uint64_t index, uint64_t id)
{
    MMSContext *m = (MMSContext *)(uintptr_t)ref;
    MMSStream *streams = av_fast_realloc(m->streams, &m->nb_streams_allocated, (index + 1) * sizeof(*streams));
    if (!streams) return false;
    m->streams = streams;
    streams[index].id = (int)id;
    return true;
}

bool ff_vive_mms_header_notice(uint64_t ref, uint64_t event, uint64_t value)
{
    MMSContext *m = (MMSContext *)(uintptr_t)ref;
    switch (event) {
    case 0: av_log(m->mms_hd, AV_LOG_ERROR, "Corrupt stream (invalid ASF header, size=%d)\n", (int)value); break;
    case 1: av_log(m->mms_hd, AV_LOG_ERROR, "Corrupt stream (header chunksize %"PRId64" is invalid)\n", (int64_t)value); break;
    case 2: av_log(m->mms_hd, AV_LOG_ERROR, "Corrupt stream (too large pkt_len %d)\n", (int)value); break;
    case 3: av_log(m->mms_hd, AV_LOG_ERROR, "Corrupt stream (too many A/V streams)\n"); break;
    case 4: av_log(m->mms_hd, AV_LOG_ERROR, "Corrupt stream (next stream name length is not in the buffer)\n"); break;
    case 5: av_log(m->mms_hd, AV_LOG_ERROR, "Corrupt stream (next extension system info length is not in the buffer)\n"); break;
    case 6: av_log(m->mms_hd, AV_LOG_ERROR, "Corrupt stream (the last extension system info length is invalid)\n"); break;
    }
    return true;
}

int ff_mms_asf_header_parser(MMSContext *m)
{
    uint64_t status, count, packet;
    if (!vive_url_mms_index((uintptr_t)m, m->asf_header, m->asf_header_size, m->asf_packet_len, sizeof(m->in_buffer),
                            sizeof(m->out_buffer), MMS_MAX_STREAMS, AVERROR_INVALIDDATA, AVERROR(ENOMEM),
                            &status, &count, &packet)) return AVERROR_BUG;
    m->stream_num = (int)count;
    m->asf_packet_len = (int)packet;
    return (int)status;
}

int ff_mms_read_header(MMSContext *m, uint8_t *dst, int size)
{
    uint64_t n, next, exhausted;
    if (!vive_url_mms_copy(m->asf_header, m->asf_header_size, m->asf_header_read_size, dst, size, &n, &next, &exhausted))
        return AVERROR_BUG;
    if (exhausted) av_freep(&m->asf_header);
    m->asf_header_read_size = (int)next;
    return (int)n;
}

int ff_mms_read_data(MMSContext *m, uint8_t *dst, int size)
{
    uint64_t n, next, exhausted;
    if (!vive_url_mms_copy(m->read_in_ptr, m->remaining_in_len, 0, dst, size, &n, &next, &exhausted))
        return AVERROR_BUG;
    m->remaining_in_len -= (int)n;
    m->read_in_ptr += n;
    return (int)n;
}
