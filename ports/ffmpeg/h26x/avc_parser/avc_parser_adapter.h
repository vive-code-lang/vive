/* SPDX-License-Identifier: LGPL-2.1-or-later
 * H.264 parser. Copyright (c) 2003 Michael Niedermayer.
 */
#ifdef VIVE_AVC_PARSER_LOCAL
#include VIVE_AVC_PARSER_LOCAL
#else
#include <vive_avc_parser.h>
#endif

static int h264_find_frame_end(H264ParseContext *p, const uint8_t *buf,
                               int size, void *logctx)
{
    uint64_t state, found, count, mb, next, bad, remaining;
    if (p->is_avc && !p->nal_length_size)
        av_log(logctx, AV_LOG_ERROR, "AVC-parser: nal length size invalid\n");
    if (!vive_avc_frame_end(buf, size ? (size_t)size + AV_INPUT_BUFFER_PADDING_SIZE : 0,
                            p->parse_history, sizeof(p->parse_history), size, p->is_avc,
                            p->nal_length_size, p->pc.state, p->pc.frame_start_found,
                            p->parse_history_count, (uint32_t)p->parse_last_mb,
                            &state, &found, &count, &mb, &next, &bad, &remaining))
        return AVERROR_INVALIDDATA;
    p->pc.state = state;
    p->pc.frame_start_found = found;
    p->parse_history_count = count;
    p->parse_last_mb = mb;
    if (bad != UINT64_MAX)
        av_log(logctx, AV_LOG_ERROR, "AVC-parser: nal size %"PRId64" remaining %d\n",
               (int64_t)bad, (int)remaining);
    return (int)next;
}

#include "avc_mmco_adapter.h"
#include "avc_slice_adapter.h"
#include "avc_packet_adapter.h"
