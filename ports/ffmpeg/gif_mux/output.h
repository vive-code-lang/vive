/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_GIF_OUTPUT_H
#define VIVE_FFMPEG_GIF_OUTPUT_H
#include <vive_gif_mux.h>
#include <value-results/vive_gif_mux_duration.h>
#include <value-results/vive_gif_mux_layout.h>

static int gif_emit_packet(GIFContext *gif, AVIOContext *io,
                           const AVPacket *pkt, const AVPacket *next)
{
    int first = !avio_tell(io);
    struct vive_gif_mux_layout_result layout =
        vive_gif_mux_layout(pkt->data, pkt->size, first);
    if (!layout.ok || !layout.out_valid)
        return AVERROR(EINVAL);

    if (layout.out_trailer < 2)
        gif->have_end = layout.out_trailer;
    if (layout.out_prefix)
        avio_write(io, pkt->data, layout.out_prefix);

    if (first && gif->loop >= 0) {
        uint8_t extension[19];
        if (!vive_gif_mux_loop(extension, sizeof(extension), gif->loop))
            return AVERROR(EINVAL);
        avio_write(io, extension, sizeof(extension));
    }
    size_t start = layout.out_body;
    if (layout.out_delay) {
        const struct vive_gif_mux_duration_result delay =
            vive_gif_mux_duration(pkt->pts, next ? next->pts : 0,
                                  next && next->pts != AV_NOPTS_VALUE,
                                  !next, gif->last_delay, pkt->duration, gif->duration);
        if (!delay.ok)
            return AVERROR(EINVAL);
        gif->duration = delay.out_ticks;
        avio_write(io, pkt->data + start, layout.out_delay - start);
        avio_wl16(io, gif->duration);
        start = layout.out_delay + 2;
    }
    if (pkt->size > start)
        avio_write(io, pkt->data + start, pkt->size - start);
    return 0;
}
#endif
