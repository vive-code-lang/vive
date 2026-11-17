/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFProbeRead {
    AVTextFormatContext *tfc;
    InputFile *file;
    AVFrame *frame;
    AVPacket *pkt;
    AVSubtitle subtitle;
} FFProbeRead;

static FFProbeRead *probe_read(uint64_t word) { return (FFProbeRead *)(uintptr_t)word; }
static InputStream *probe_ist(FFProbeRead *r) { return &r->file->streams[r->pkt->stream_index]; }

bool ff_vive_probe_pull(uint64_t io, uint64_t *status)
{
    FFProbeRead *r = probe_read(io);
    *status = (int64_t)av_read_frame(r->file->fmt_ctx, r->pkt);
    return true;
}

bool ff_vive_probe_stream_sizes(uint64_t io, uint64_t *registered, uint64_t *known)
{
    *registered = probe_read(io)->file->fmt_ctx->nb_streams;
    *known = nb_streams;
    return true;
}

bool ff_vive_probe_grow(uint64_t io, uint64_t size, uint64_t *status)
{
    int ret = 0;
    REALLOCZ_ARRAY_STREAM(nb_streams_frames, nb_streams, size);
    REALLOCZ_ARRAY_STREAM(nb_streams_packets, nb_streams, size);
    REALLOCZ_ARRAY_STREAM(selected_streams, nb_streams, size);
    REALLOCZ_ARRAY_STREAM(streams_with_closed_captions, nb_streams, size);
    REALLOCZ_ARRAY_STREAM(streams_with_film_grain, nb_streams, size);
    nb_streams = size;
end:
    *status = (int64_t)ret;
    return true;
}

bool ff_vive_probe_packet_info(uint64_t io, uint64_t *selected, uint64_t *pts, uint64_t *dts)
{
    AVPacket *pkt = probe_read(io)->pkt;
    *selected = selected_streams[pkt->stream_index];
    *pts = pkt->pts;
    *dts = pkt->dts;
    return true;
}

bool ff_vive_probe_time(uint64_t io, uint64_t stamp, uint64_t *us)
{
    *us = av_rescale_q((int64_t)stamp, probe_ist(probe_read(io))->st->time_base, AV_TIME_BASE_Q);
    return true;
}

bool ff_vive_probe_emit_packet(uint64_t io, uint64_t index)
{
    FFProbeRead *r = probe_read(io);
    show_packet(r->tfc, r->file, r->pkt, index);
    return true;
}

bool ff_vive_probe_count_packet(uint64_t io)
{
    nb_streams_packets[probe_read(io)->pkt->stream_index]++;
    return true;
}

bool ff_vive_probe_attach(uint64_t io, uint64_t *status)
{
    AVPacket *pkt = probe_read(io)->pkt;
    FrameData *data;
    pkt->opaque_ref = av_buffer_allocz(sizeof(*data));
    *status = pkt->opaque_ref ? 0 : (int64_t)AVERROR(ENOMEM);
    if (pkt->opaque_ref) {
        data = (FrameData *)pkt->opaque_ref->data;
        data->pkt_pos = pkt->pos;
        data->pkt_size = pkt->size;
    }
    return true;
}

bool ff_vive_probe_packet_unref(uint64_t io) { av_packet_unref(probe_read(io)->pkt); return true; }
bool ff_vive_probe_stream_count(uint64_t io, uint64_t *n) { *n = probe_read(io)->file->nb_streams; return true; }
bool ff_vive_probe_drain_stream(uint64_t io, uint64_t i) { probe_read(io)->pkt->stream_index = i; return true; }
bool ff_vive_probe_flush_decoder(uint64_t io)
{
    AVCodecContext *decoder = probe_ist(probe_read(io))->dec_ctx;
    if (decoder) avcodec_flush_buffers(decoder);
    return true;
}

bool ff_vive_probe_decoder(uint64_t io, uint64_t *present, uint64_t *media)
{
    InputStream *ist = probe_ist(probe_read(io));
    *present = ist->dec_ctx != NULL;
    *media = (int64_t)ist->st->codecpar->codec_type;
    return true;
}

static bool probe_decode_status(int ret, uint64_t *status, uint64_t *again, uint64_t *eof)
{
    *status = (int64_t)ret;
    *again = ret == AVERROR(EAGAIN);
    *eof = ret == AVERROR_EOF;
    return true;
}

bool ff_vive_probe_send(uint64_t io, uint64_t *status, uint64_t *again, uint64_t *eof)
{
    FFProbeRead *r = probe_read(io);
    return probe_decode_status(avcodec_send_packet(probe_ist(r)->dec_ctx, r->pkt), status, again, eof);
}

bool ff_vive_probe_receive(uint64_t io, uint64_t *status, uint64_t *again, uint64_t *eof)
{
    FFProbeRead *r = probe_read(io);
    return probe_decode_status(avcodec_receive_frame(probe_ist(r)->dec_ctx, r->frame), status, again, eof);
}

bool ff_vive_probe_subtitle(uint64_t io, uint64_t *status, uint64_t *got)
{
    FFProbeRead *r = probe_read(io);
    int available = 0;
    *status = (int64_t)avcodec_decode_subtitle2(probe_ist(r)->dec_ctx, &r->subtitle, &available, r->pkt);
    *got = available;
    return true;
}

bool ff_vive_probe_clear_log(uint64_t io) { clear_log(1); return true; }
bool ff_vive_probe_count_frame(uint64_t io) { nb_streams_frames[probe_read(io)->pkt->stream_index]++; return true; }
bool ff_vive_probe_emit_frame(uint64_t io)
{
    FFProbeRead *r = probe_read(io);
    show_frame(r->tfc, r->frame, probe_ist(r)->st, r->file->fmt_ctx);
    return true;
}
bool ff_vive_probe_emit_subtitle(uint64_t io)
{
    FFProbeRead *r = probe_read(io);
    show_subtitle(r->tfc, &r->subtitle, probe_ist(r)->st, r->file->fmt_ctx);
    return true;
}
bool ff_vive_probe_free_subtitle(uint64_t io) { avsubtitle_free(&probe_read(io)->subtitle); return true; }
bool ff_vive_probe_frame_sides(uint64_t io, uint64_t *n) { *n = probe_read(io)->frame->nb_side_data; return true; }
bool ff_vive_probe_analyze_side(uint64_t io, uint64_t index)
{
    FFProbeRead *r = probe_read(io);
    int stream = r->pkt->stream_index;
    switch (r->frame->side_data[index]->type) {
    case AV_FRAME_DATA_A53_CC: streams_with_closed_captions[stream] = 1; break;
    case AV_FRAME_DATA_FILM_GRAIN_PARAMS: streams_with_film_grain[stream] = 1; break;
    default: break;
    }
    return true;
}
