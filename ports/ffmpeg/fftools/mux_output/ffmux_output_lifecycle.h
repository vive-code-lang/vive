/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_mux_output.h"
static void mux_final_stats(Muxer *mux);

typedef struct FFMLSDP {
    AVFormatContext **formats;
    AVIOContext *output;
    char text[16384];
} FFMLSDP;

#define FFML(type, handle) ((type *)(uintptr_t)(handle))

bool ffml_sdp_allocate(uint64_t job, uint64_t count, uint64_t *allocated)
{
    FFMLSDP *s = FFML(FFMLSDP, job);
    s->formats = av_malloc_array(count, sizeof(*s->formats));
    *allocated = !!s->formats;
    return true;
}

bool ffml_sdp_output(uint64_t index, uint64_t *format, uint64_t *rtp)
{
    AVFormatContext *fc = mux_from_of(output_files[index])->fc;
    *format = (uintptr_t)fc;
    *rtp = !strcmp(fc->oformat->name, "rtp");
    return true;
}

bool ffml_sdp_append(uint64_t job, uint64_t index, uint64_t format)
{
    FFML(FFMLSDP, job)->formats[index] = FFML(AVFormatContext, format);
    return true;
}

bool ffml_sdp_create(uint64_t job, uint64_t size, uint64_t *status)
{
    FFMLSDP *s = FFML(FFMLSDP, job);
    *status = av_sdp_create(s->formats, size, s->text, sizeof(s->text));
    return true;
}

bool ffml_sdp_stdout(uint64_t job)
{
    printf("SDP:\n%s\n", FFML(FFMLSDP, job)->text);
    fflush(stdout);
    return true;
}

bool ffml_sdp_open(uint64_t job, uint64_t filename, uint64_t *status)
{
    *status = avio_open2(&FFML(FFMLSDP, job)->output, FFML(const char, filename),
                         AVIO_FLAG_WRITE, &int_cb, NULL);
    return true;
}

bool ffml_sdp_write_close(uint64_t job)
{
    FFMLSDP *s = FFML(FFMLSDP, job);
    avio_print(s->output, s->text);
    avio_closep(&s->output);
    return true;
}

bool ffml_sdp_release(uint64_t job)
{
    av_freep(&FFML(FFMLSDP, job)->formats);
    return true;
}

bool ffml_sdp_empty(void)
{
    av_log(NULL, AV_LOG_ERROR, "No output streams in the SDP.\n");
    return true;
}

bool ffml_sdp_open_error(uint64_t filename)
{
    av_log(NULL, AV_LOG_ERROR, "Failed to open sdp file '%s'\n", FFML(const char, filename));
    return true;
}

bool ffml_write_header(uint64_t output, uint64_t *status)
{
    Muxer *mux = FFML(Muxer, output);
    *status = avformat_write_header(mux->fc, &mux->opts);
    return true;
}

bool ffml_header_ready(uint64_t output)
{
    Muxer *mux = FFML(Muxer, output);
    mux->header_written = 1;
    av_dump_format(mux->fc, mux->of.index, mux->fc->url, 1);
    atomic_fetch_add(&nb_output_dumped, 1);
    return true;
}

bool ffml_header_error(uint64_t output, uint64_t status)
{
    av_log(FFML(Muxer, output), AV_LOG_ERROR,
           "Could not write header (incorrect codec parameters ?): %s\n", av_err2str((int)status));
    return true;
}

bool ffml_source_parameters(uint64_t stream, uint64_t *params)
{
    *params = (uintptr_t)FFML(MuxStream, stream)->par_in;
    return true;
}

bool ffml_target_parameters(uint64_t stream, uint64_t *params)
{
    *params = (uintptr_t)FFML(MuxStream, stream)->ost.st->codecpar;
    return true;
}

bool ffml_copy_parameters(uint64_t dst, uint64_t src, uint64_t *status)
{
    *status = avcodec_parameters_copy(FFML(AVCodecParameters, dst),
                                      FFML(const AVCodecParameters, src));
    return true;
}

bool ffml_filter_context(uint64_t stream, uint64_t *ctx)
{
    *ctx = (uintptr_t)FFML(MuxStream, stream)->bsf_ctx;
    return true;
}

bool ffml_filter_parameters(uint64_t filter, uint64_t *src, uint64_t *dst)
{
    AVBSFContext *ctx = FFML(AVBSFContext, filter);
    *src = (uintptr_t)ctx->par_in;
    *dst = (uintptr_t)ctx->par_out;
    return true;
}

bool ffml_filter_input_clock(uint64_t stream, uint64_t filter)
{
    FFML(AVBSFContext, filter)->time_base_in = FFML(MuxStream, stream)->ost.st->time_base;
    return true;
}

bool ffml_filter_init(uint64_t filter, uint64_t *status)
{
    *status = av_bsf_init(FFML(AVBSFContext, filter));
    return true;
}

bool ffml_filter_error(uint64_t stream, uint64_t filter)
{
    av_log(FFML(MuxStream, stream), AV_LOG_ERROR, "Error initializing bitstream filter: %s\n",
           FFML(AVBSFContext, filter)->filter->name);
    return true;
}

bool ffml_filter_output_clock(uint64_t stream, uint64_t filter)
{
    FFML(MuxStream, stream)->ost.st->time_base = FFML(AVBSFContext, filter)->time_base_out;
    return true;
}

bool ffml_filter_packet(uint64_t stream, uint64_t *packet)
{
    MuxStream *ms = FFML(MuxStream, stream);
    ms->bsf_pkt = av_packet_alloc();
    *packet = (uintptr_t)ms->bsf_pkt;
    return true;
}

bool ffml_timebase(uint64_t stream, uint64_t *num, uint64_t *den)
{
    AVRational tb = FFML(MuxStream, stream)->ost.st->time_base;
    *num = tb.num;
    *den = tb.den;
    return true;
}

bool ffml_encoder_clock(uint64_t stream, uint64_t encoder)
{
    AVStream *st = FFML(MuxStream, stream)->ost.st;
    st->time_base = av_add_q(FFML(const AVCodecContext, encoder)->time_base, (AVRational){0, 1});
    return true;
}

bool ffml_encoder_params(uint64_t stream, uint64_t encoder, uint64_t *status)
{
    MuxStream *ms = FFML(MuxStream, stream);
    const AVCodecContext *enc = FFML(const AVCodecContext, encoder);
    ms->ost.st->avg_frame_rate = enc->framerate;
    ms->ost.st->sample_aspect_ratio = enc->sample_aspect_ratio;
    *status = avcodec_parameters_from_context(ms->par_in, enc);
    return true;
}

bool ffml_encoder_error(uint64_t stream)
{
    av_log(FFML(MuxStream, stream), AV_LOG_FATAL, "Error initializing the output stream codec parameters.\n");
    return true;
}

bool ffml_stream_state(uint64_t stream, uint64_t *duration, uint64_t *index)
{
    MuxStream *ms = FFML(MuxStream, stream);
    *duration = ms->stream_duration;
    *index = ms->sch_idx;
    return true;
}

bool ffml_set_duration(uint64_t stream)
{
    MuxStream *ms = FFML(MuxStream, stream);
    ms->ost.st->duration = av_rescale_q(ms->stream_duration, ms->stream_duration_tb,
                                        ms->ost.st->time_base);
    return true;
}

bool ffml_stream_ready(uint64_t output, uint64_t index, uint64_t *status)
{
    Muxer *mux = FFML(Muxer, output);
    *status = sch_mux_stream_ready(mux->sch, mux->of.index, index);
    return true;
}

bool ffml_header_written(uint64_t output, uint64_t *written)
{
    *written = !!FFML(Muxer, output)->header_written;
    return true;
}

bool ffml_write_trailer(uint64_t output, uint64_t *status)
{
    *status = av_write_trailer(FFML(Muxer, output)->fc);
    return true;
}

bool ffml_trailer_error(uint64_t output, uint64_t stage, uint64_t status)
{
    Muxer *mux = FFML(Muxer, output);
    switch (stage) {
    case 0:
        av_log(mux, AV_LOG_ERROR, "Nothing was written into output file, because "
               "at least one of its streams received no packets.\n");
        break;
    case 1:
        av_log(mux, AV_LOG_ERROR, "Error writing trailer: %s\n", av_err2str((int)status));
        break;
    case 2:
        av_log(mux, AV_LOG_ERROR, "Error closing file: %s\n", av_err2str((int)status));
        break;
    }
    return true;
}

bool ffml_save_size(uint64_t output)
{
    Muxer *mux = FFML(Muxer, output);
    atomic_store(&mux->last_filesize, filesize(mux->fc->pb));
    return true;
}

bool ffml_mux_io(uint64_t output, uint64_t *ctx)
{
    *ctx = (uintptr_t)FFML(Muxer, output)->fc;
    return true;
}

bool ffml_has_file(uint64_t context, uint64_t *file)
{
    *file = !(FFML(AVFormatContext, context)->oformat->flags & AVFMT_NOFILE);
    return true;
}

bool ffml_close_file(uint64_t context, uint64_t *status)
{
    *status = avio_closep(&FFML(AVFormatContext, context)->pb);
    return true;
}

bool ffml_final_stats(uint64_t output)
{
    mux_final_stats(FFML(Muxer, output));
    return true;
}

bool ffml_stream_count(uint64_t output, uint64_t *count)
{
    *count = FFML(Muxer, output)->of.nb_streams;
    return true;
}

bool ffml_abort_flags(uint64_t *stream, uint64_t *file)
{
    *stream = !!(abort_on_flags & ABORT_ON_FLAG_EMPTY_OUTPUT_STREAM);
    *file = !!(abort_on_flags & ABORT_ON_FLAG_EMPTY_OUTPUT);
    return true;
}

bool ffml_output_counts(uint64_t output, uint64_t index, uint64_t *packets,
                        uint64_t *encoded, uint64_t *pass1, uint64_t *pass2)
{
    OutputStream *ost = FFML(Muxer, output)->of.streams[index];
    int flags = ost->enc ? ost->enc->enc_ctx->flags : 0;
    *packets = atomic_load(&ost->packets_written);
    *encoded = !!ost->enc;
    *pass1 = !!(flags & AV_CODEC_FLAG_PASS1);
    *pass2 = !!(flags & AV_CODEC_FLAG_PASS2);
    return true;
}

bool ffml_empty_stream(uint64_t output, uint64_t index)
{
    av_log(FFML(Muxer, output)->of.streams[index], AV_LOG_FATAL, "Empty output stream\n");
    return true;
}

bool ffml_empty_file(uint64_t output, uint64_t fatal, uint64_t pass1)
{
    av_log(FFML(Muxer, output), fatal ? AV_LOG_FATAL : AV_LOG_WARNING,
           "Output file is empty, nothing was encoded%s\n",
           pass1 ? "" : "(check -ss / -t / -frames parameters if used)");
    return true;
}

bool ffml_release_handle(uint64_t owner, uint64_t *output)
{
    *output = (uintptr_t)*FFML(OutputFile *, owner);
    return true;
}

bool ffml_free_queue(uint64_t output)
{
    sq_free(&FFML(Muxer, output)->sq_mux);
    return true;
}

bool ffml_stream_slot(uint64_t output, uint64_t index, uint64_t *slot, uint64_t *stream)
{
    OutputStream **post = &FFML(Muxer, output)->of.streams[index];
    *slot = (uintptr_t)post;
    *stream = (uintptr_t)*post;
    return true;
}

bool ffml_release_pipeline(uint64_t stream, uint64_t *has_log)
{
    OutputStream *ost = FFML(OutputStream, stream);
    enc_free(&ost->enc);
    fg_free(&ost->fg_simple);
    *has_log = !!ost->logfile;
    return true;
}

bool ffml_close_stream_log(uint64_t stream, uint64_t *status)
{
    OutputStream *ost = FFML(OutputStream, stream);
    *status = fclose(ost->logfile);
    ost->logfile = NULL;
    return true;
}

bool ffml_stream_log_error(uint64_t stream)
{
    av_log(FFML(MuxStream, stream), AV_LOG_ERROR,
           "Error closing logfile, loss of information possible: %s\n", av_err2str(AVERROR(errno)));
    return true;
}

bool ffml_release_stream_fields(uint64_t stream)
{
    MuxStream *ms = FFML(MuxStream, stream);
    OutputStream *ost = &ms->ost;
    avcodec_parameters_free(&ms->par_in);
    av_bsf_free(&ms->bsf_ctx);
    av_packet_free(&ms->bsf_pkt);
    av_packet_free(&ms->pkt);
    av_freep(&ost->kf.pts);
    av_expr_free(ost->kf.pexpr);
    av_freep(&ost->logfile_prefix);
    av_freep(&ost->attachment_filename);
    return true;
}

bool ffml_stats_handle(uint64_t stream, uint64_t kind, uint64_t *stats)
{
    MuxStream *ms = FFML(MuxStream, stream);
    EncStats *handles[] = { &ms->ost.enc_stats_pre, &ms->ost.enc_stats_post, &ms->stats };
    *stats = (uintptr_t)handles[kind];
    return true;
}

bool ffml_stats_components(uint64_t stats, uint64_t *count)
{
    *count = FFML(EncStats, stats)->nb_components;
    return true;
}

bool ffml_free_component(uint64_t stats, uint64_t index)
{
    av_freep(&FFML(EncStats, stats)->components[index].str);
    return true;
}

bool ffml_free_components(uint64_t stats, uint64_t *locked)
{
    EncStats *es = FFML(EncStats, stats);
    av_freep(&es->components);
    *locked = !!es->lock_initialized;
    return true;
}

bool ffml_free_lock(uint64_t stats)
{
    EncStats *es = FFML(EncStats, stats);
    pthread_mutex_destroy(&es->lock);
    es->lock_initialized = 0;
    return true;
}

bool ffml_free_owner(uint64_t owner)
{
    av_freep(FFML(void, owner));
    return true;
}

bool ffml_release_mux_fields(uint64_t output)
{
    Muxer *mux = FFML(Muxer, output);
    av_freep(&mux->of.streams);
    av_freep(&mux->sch_stream_idx);
    av_dict_free(&mux->opts);
    av_dict_free(&mux->enc_opts_used);
    av_packet_free(&mux->sq_pkt);
    return true;
}

bool ffml_release_format(uint64_t output)
{
    Muxer *mux = FFML(Muxer, output);
    avformat_free_context(mux->fc);
    mux->fc = NULL;
    return true;
}

#undef FFML
