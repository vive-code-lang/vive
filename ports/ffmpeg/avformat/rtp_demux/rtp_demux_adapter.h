/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtp_demux.h>
#include <rtp_rx_rtcp_adapter.h>
#include <rtp_rx_payload_adapter.h>
#include <rtp_rx_queue.h>
#include <rtp_rx_session.h>

int ff_rtp_check_and_send_back_rr(RTPDemuxContext *s, URLContext *fd, AVIOContext *avio, int count)
{
    return vive_rx_send_rr(s, fd, avio, count);
}
void ff_rtp_send_punch_packets(URLContext *fd)
{
    vive_rx_punch(fd);
}
int ff_rtp_send_rtcp_feedback(RTPDemuxContext *s, URLContext *fd, AVIOContext *avio)
{
    return vive_rx_feedback(s, fd, avio);
}
