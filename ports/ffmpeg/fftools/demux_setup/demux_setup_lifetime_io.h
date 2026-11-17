/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked input setup. */

bool vds_drop_load(uint64_t slot, uint64_t *object)
{
    void *p;
    memcpy(&p, (const void *)(uintptr_t)slot, sizeof(p));
    *object = (uintptr_t)p;
    return true;
}

bool vds_drop_slot(uint64_t slot)
{
    av_freep((void *)(uintptr_t)slot);
    return true;
}

bool vds_drop_decoder(uint64_t stream)
{
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    dec_free(&ist->decoder);
    return true;
}

bool vds_drop_options(uint64_t stream)
{
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    av_dict_free(&ds_from_ist(ist)->decoder_opts);
    return true;
}

bool vds_drop_filters(uint64_t stream)
{
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    av_freep(&ist->filters);
    return true;
}

bool vds_drop_device(uint64_t stream)
{
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    av_freep(&ds_from_ist(ist)->dec_opts.hwaccel_device);
    return true;
}

bool vds_drop_parameters(uint64_t stream)
{
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    avcodec_parameters_free(&ist->par);
    return true;
}

bool vds_drop_frame(uint64_t stream)
{
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    av_frame_free(&ds_from_ist(ist)->decoded_params);
    return true;
}

bool vds_drop_bsf(uint64_t stream)
{
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    av_bsf_free(&ds_from_ist(ist)->bsf);
    return true;
}

bool vds_drop_info(uint64_t file, uint64_t *started, uint64_t *streams, uint64_t *groups)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    *started = demuxer_from_ifile(f)->read_started;
    *streams = f->nb_streams;
    *groups = f->nb_stream_groups;
    return true;
}

bool vds_drop_stats(uint64_t file)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    demux_final_stats(demuxer_from_ifile(f));
    return true;
}

bool vds_drop_stream(uint64_t file, uint64_t index)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    ist_free(&f->streams[index]);
    return true;
}

bool vds_drop_group(uint64_t file, uint64_t index)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    istg_free(&f->stream_groups[index]);
    return true;
}

bool vds_drop_stream_table(uint64_t file)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    av_freep(&f->streams);
    return true;
}

bool vds_drop_group_table(uint64_t file)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    av_freep(&f->stream_groups);
    return true;
}

bool vds_drop_file(uint64_t file)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    avformat_close_input(&f->ctx);
    return true;
}

bool vds_drop_heartbeat(uint64_t file)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    av_packet_free(&demuxer_from_ifile(f)->pkt_heartbeat);
    return true;
}

bool vds_stats_begin(uint64_t file, uint64_t *streams)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    av_log(f, AV_LOG_VERBOSE, "Input file #%d (%s):\n", f->index, f->ctx->url);
    *streams = f->nb_streams;
    return true;
}

bool vds_stats_stream(uint64_t file, uint64_t index, uint64_t *stream, uint64_t *kind, uint64_t *discard, uint64_t *count, uint64_t *size, uint64_t *decoding)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    InputStream *ist = f->streams[index];
    DemuxStream *ds = ds_from_ist(ist);
    *stream = (uintptr_t)ist;
    *kind = ist->par->codec_type;
    *discard = ds->discard;
    *count = ds->nb_packets;
    *size = ds->data_size;
    *decoding = ds->decoding_needed;
    return true;
}

bool vds_stats_log_stream(uint64_t file, uint64_t index, uint64_t kind, uint64_t count, uint64_t size)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    av_log(f, AV_LOG_VERBOSE, "  Input stream #%d:%d (%s): ", f->index, (int)index, av_get_media_type_string(kind));
    av_log(f, AV_LOG_VERBOSE, "%"PRIu64" packets read (%"PRIu64" bytes); ", count, size);
    return true;
}

bool vds_stats_decode(uint64_t file, uint64_t stream)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    av_log(f, AV_LOG_VERBOSE, "%"PRIu64" frames decoded; %"PRIu64" decode errors",
           ist->decoder->frames_decoded, ist->decoder->decode_errors);
    return true;
}

bool vds_stats_samples(uint64_t file, uint64_t stream)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    av_log(f, AV_LOG_VERBOSE, " (%"PRIu64" samples)", ist->decoder->samples_decoded);
    return true;
}

bool vds_stats_end(uint64_t file, uint64_t decoding)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    if (decoding)
        av_log(f, AV_LOG_VERBOSE, "; ");
    av_log(f, AV_LOG_VERBOSE, "\n");
    return true;
}

bool vds_stats_total(uint64_t file, uint64_t count, uint64_t size)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    av_log(f, AV_LOG_VERBOSE, "  Total: %"PRIu64" packets (%"PRIu64" bytes) demuxed\n", count, size);
    return true;
}
