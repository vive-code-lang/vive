/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffmpeg_mux_init.c, access to its private output stream builder. */
#include "vive_ffmpeg_stream_selection.h"

typedef struct {
    Muxer *mux;
    const OptionsContext *options;
} FFViveSelection;

static int of_add_attachments(Muxer *mux, const OptionsContext *o);

static FFViveSelection *ffsel_job(uint64_t word) { return (FFViveSelection *)(uintptr_t)word; }
static const StreamMap *ffsel_mapping(uint64_t word) { return (const StreamMap *)(uintptr_t)word; }

bool ffsel_inputs(uint64_t *n) { *n = nb_input_files; return true; }
bool ffsel_streams(uint64_t file, uint64_t *n) { *n = input_files[file]->nb_streams; return true; }
bool ffsel_groups(uint64_t file, uint64_t *n) { *n = input_files[file]->nb_stream_groups; return true; }
bool ffsel_tile(uint64_t file, uint64_t index, uint64_t *usable, uint64_t *w, uint64_t *h,
                uint64_t *preferred, uint64_t *members)
{
    const InputStreamGroup *g = input_files[file]->stream_groups[index];
    *usable = g->fg && g->stg->type == AV_STREAM_GROUP_PARAMS_TILE_GRID;
    *w = *usable ? g->stg->params.tile_grid->width : 0;
    *h = *usable ? g->stg->params.tile_grid->height : 0;
    *preferred = !!(g->stg->disposition & AV_DISPOSITION_DEFAULT);
    *members = g->stg->nb_streams;
    return true;
}
bool ffsel_tile_packet(uint64_t file, uint64_t group, uint64_t member, uint64_t *seen)
{
    const AVStream *s = input_files[file]->stream_groups[group]->stg->streams[member];
    *seen = !!(s->event_flags & AVSTREAM_EVENT_FLAG_NEW_PACKETS);
    return true;
}

bool ffsel_stream(uint64_t file, uint64_t index, uint64_t *kind, uint64_t *discarded, uint64_t *enhance,
                  uint64_t *w, uint64_t *h, uint64_t *channels, uint64_t *packet, uint64_t *preferred,
                  uint64_t *attached, uint64_t *codec)
{
    const InputStream *ist = input_files[file]->streams[index];
    const AVStream *s = ist->st;
    const AVCodecParameters *p = s->codecpar;
    const AVCodecDescriptor *desc = avcodec_descriptor_get(p->codec_id);
    *kind = (int64_t)p->codec_type;
    *discarded = ist->user_set_discard == AVDISCARD_ALL;
    *enhance = desc && (desc->props & AV_CODEC_PROP_ENHANCEMENT);
    *w = p->width;
    *h = p->height;
    *channels = p->ch_layout.nb_channels;
    *packet = !!(s->event_flags & AVSTREAM_EVENT_FLAG_NEW_PACKETS);
    *preferred = !!(s->disposition & AV_DISPOSITION_DEFAULT);
    *attached = !!(s->disposition & AV_DISPOSITION_ATTACHED_PIC);
    *codec = p->codec_id;
    return true;
}
bool ffsel_guess(uint64_t job, uint64_t kind, uint64_t *codec)
{
    AVFormatContext *oc = ffsel_job(job)->mux->fc;
    *codec = av_guess_codec(oc->oformat, NULL, oc->url, NULL, (enum AVMediaType)kind);
    return true;
}
bool ffsel_pictures(uint64_t job, uint64_t *only)
{
    const AVOutputFormat *fmt = ffsel_job(job)->mux->fc->oformat;
    *only = avformat_query_codec(fmt, fmt->video_codec, 0) == MKTAG('A','P','I','C');
    return true;
}
bool ffsel_sub_output(uint64_t job, uint64_t *named, uint64_t *codec)
{
    FFViveSelection *selection = ffsel_job(job);
    const AVCodec *enc = avcodec_find_encoder(selection->mux->fc->oformat->subtitle_codec);
    *named = !!opt_match_per_type_str(&selection->options->codec_names, 's');
    *codec = enc ? enc->id : AV_CODEC_ID_NONE;
    return true;
}
bool ffsel_sub_props(uint64_t codec, uint64_t *known, uint64_t *flags, uint64_t *props)
{
    const AVCodecDescriptor *desc = avcodec_descriptor_get((enum AVCodecID)codec);
    *known = !!desc;
    *props = desc ? desc->props : 0;
    *flags = *props & (AV_CODEC_PROP_TEXT_SUB | AV_CODEC_PROP_BITMAP_SUB);
    return true;
}
bool ffsel_append(uint64_t job, uint64_t file, uint64_t index, uint64_t view, uint64_t *status)
{
    FFViveSelection *j = ffsel_job(job);
    InputStream *s = input_files[file]->streams[index];
    *status = (int64_t)ost_add(j->mux, j->options, s->st->codecpar->codec_type, s,
                               NULL, (const ViewSpecifier *)(uintptr_t)view, NULL);
    return true;
}
bool ffsel_append_group(uint64_t job, uint64_t file, uint64_t index, uint64_t *status)
{
    FFViveSelection *j = ffsel_job(job);
    FilterGraph *g = input_files[file]->stream_groups[index]->fg;
    av_assert0(g->nb_outputs == 1);
    av_log(j->mux, AV_LOG_VERBOSE, "Creating output stream from stream group derived complex filtergraph %d.\n", g->index);
    *status = (int64_t)ost_add(j->mux, j->options, AVMEDIA_TYPE_VIDEO, NULL, g->outputs[0], NULL, NULL);
    return true;
}
bool ffsel_graph_count(uint64_t *count) { *count = nb_filtergraphs; return true; }
bool ffsel_outputs(uint64_t graph, uint64_t *count) { *count = filtergraphs[graph]->nb_outputs; return true; }
bool ffsel_label_matches(uint64_t map, uint64_t graph, uint64_t index, uint64_t *match)
{
    const char *label = filtergraphs[graph]->outputs[index]->linklabel;
    *match = label && !strcmp(ffsel_mapping(map)->linklabel, label);
    return true;
}
bool ffsel_append_label(uint64_t job, uint64_t map, uint64_t graph, uint64_t index, uint64_t *status)
{
    FFViveSelection *j = ffsel_job(job);
    FilterGraph *g = filtergraphs[graph];
    OutputFilter *out = g->outputs[index];
    av_log(j->mux, AV_LOG_VERBOSE, "Creating output stream from an explicitly mapped complex filtergraph %d, output [%s]\n",
           g->index, ffsel_mapping(map)->linklabel);
    *status = (int64_t)ost_add(j->mux, j->options, out->type, NULL, out, NULL, NULL);
    return true;
}
bool ffsel_map(uint64_t map, uint64_t *disabled, uint64_t *label, uint64_t *file, uint64_t *index, uint64_t *view)
{
    const StreamMap *m = ffsel_mapping(map);
    *disabled = m->disabled;
    *label = !!m->linklabel;
    *file = m->file_index;
    *index = m->stream_index;
    *view = m->vs.type == VIEW_SPECIFIER_TYPE_NONE ? 0 : (uintptr_t)&m->vs;
    return true;
}
bool ffsel_enabled(uint64_t job, uint64_t kind, uint64_t *enabled)
{
    const OptionsContext *o = ffsel_job(job)->options;
    switch ((int)kind) {
    case AVMEDIA_TYPE_SUBTITLE: *enabled = !o->subtitle_disable; break;
    case AVMEDIA_TYPE_AUDIO: *enabled = !o->audio_disable; break;
    case AVMEDIA_TYPE_VIDEO: *enabled = !o->video_disable; break;
    case AVMEDIA_TYPE_DATA: *enabled = !o->data_disable; break;
    default: *enabled = 1;
    }
    return true;
}
bool ffsel_unknown(uint64_t *copy, uint64_t *ignore)
{
    *copy = copy_unknown_streams;
    *ignore = ignore_unknown_streams;
    return true;
}
bool ffsel_error(uint64_t job, uint64_t map, uint64_t reason, uint64_t *status)
{
    Muxer *mux = ffsel_job(job)->mux;
    const StreamMap *m = ffsel_mapping(map);
    *status = (int64_t)AVERROR(EINVAL);
    switch (reason) {
    case 0:
        av_log(mux, AV_LOG_FATAL, "Output with label '%s' does not exist in any defined filter graph, or was already used elsewhere.\n", m->linklabel);
        break;
    case 1:
        av_log(mux, AV_LOG_FATAL, "Stream #%d:%d is disabled and cannot be mapped.\n", m->file_index, m->stream_index);
        break;
    case 2:
    case 3:
        av_log(mux, reason == 2 ? AV_LOG_WARNING : AV_LOG_FATAL, "Cannot map stream #%d:%d - unsupported type.\n", m->file_index, m->stream_index);
        if (reason == 2) *status = 0;
        else av_log(mux, AV_LOG_FATAL, "If you want unsupported types ignored instead of failing, please use the -ignore_unknown option\n"
                    "If you want them copied, please use -copy_unknown\n");
        break;
    case 4:
        av_log(mux, AV_LOG_ERROR, "View specifier given for mapping a %s input stream\n",
               av_get_media_type_string(input_files[m->file_index]->streams[m->stream_index]->st->codecpar->codec_type));
        break;
    }
    return true;
}

bool ffsel_settings(uint64_t job, uint64_t *disabled, uint64_t *maps, uint64_t *shortest)
{
    const OptionsContext *o = ffsel_job(job)->options;
    *disabled = o->video_disable * (1 << AVMEDIA_TYPE_VIDEO) | o->audio_disable * (1 << AVMEDIA_TYPE_AUDIO) |
                o->subtitle_disable * (1 << AVMEDIA_TYPE_SUBTITLE) | o->data_disable * (1 << AVMEDIA_TYPE_DATA);
    *maps = o->nb_stream_maps;
    *shortest = o->shortest;
    return true;
}
bool ffsel_pad(uint64_t graph, uint64_t index, uint64_t *named, uint64_t *bound, uint64_t *kind)
{
    const OutputFilter *f = filtergraphs[graph]->outputs[index];
    *named = !!f->linklabel;
    *bound = f->bound;
    *kind = (int64_t)f->type;
    return true;
}
bool ffsel_append_unlabeled(uint64_t job, uint64_t graph, uint64_t index, uint64_t automatic, uint64_t *status)
{
    FFViveSelection *j = ffsel_job(job);
    FilterGraph *g = filtergraphs[graph];
    OutputFilter *out = g->outputs[index];
    av_log(j->mux, AV_LOG_VERBOSE, "Creating output stream from unlabeled output of complex filtergraph %d.", g->index);
    if (automatic) av_log(j->mux, AV_LOG_VERBOSE, " This overrides automatic %s mapping.", av_get_media_type_string(out->type));
    av_log(j->mux, AV_LOG_VERBOSE, "\n");
    *status = (int64_t)ost_add(j->mux, j->options, out->type, NULL, out, NULL, NULL);
    return true;
}
bool ffsel_log_mapping(uint64_t job, uint64_t manual)
{
    av_log(ffsel_job(job)->mux, AV_LOG_VERBOSE, "%s", manual ? "Adding streams from explicit maps...\n"
           : "No explicit maps, mapping streams automatically...\n");
    return true;
}
bool ffsel_mapping_at(uint64_t job, uint64_t index, uint64_t *map)
{
    *map = (uintptr_t)&ffsel_job(job)->options->stream_maps[index];
    return true;
}
bool ffsel_attachments(uint64_t job, uint64_t *status)
{
    FFViveSelection *j = ffsel_job(job);
    *status = (int64_t)of_add_attachments(j->mux, j->options);
    return true;
}
bool ffsel_mux_count(uint64_t job, uint64_t *count) { *count = ffsel_job(job)->mux->fc->nb_streams; return true; }
bool ffsel_heartbeat_source(uint64_t job, uint64_t i, uint64_t *enabled)
{
    *enabled = ffsel_job(job)->mux->of.streams[i]->fix_sub_duration_heartbeat;
    return true;
}
bool ffsel_heartbeat_target(uint64_t job, uint64_t i, uint64_t *subtitle, uint64_t *encoder, uint64_t *input, uint64_t *duration)
{
    const OutputStream *s = ffsel_job(job)->mux->of.streams[i];
    *subtitle = s->type == AVMEDIA_TYPE_SUBTITLE;
    *encoder = !!s->enc;
    *input = !!s->ist;
    *duration = s->ist && s->ist->fix_sub_duration;
    return true;
}
bool ffsel_connect_heartbeat(uint64_t job, uint64_t i, uint64_t j)
{
    Muxer *mux = ffsel_job(job)->mux;
    sch_mux_sub_heartbeat_add(mux->sch, mux->sch_idx, ms_from_ost(mux->of.streams[i])->sch_idx,
                              ms_from_ost(mux->of.streams[j])->sch_idx_src);
    return true;
}
bool ffsel_output_info(uint64_t job, uint64_t i, uint64_t *kind, uint64_t *pad, uint64_t *filter)
{
    MuxStream *s = ms_from_ost(ffsel_job(job)->mux->of.streams[i]);
    *kind = (int64_t)s->ost.type;
    *pad = !!s->apad;
    *filter = !!s->ost.filter;
    return true;
}
bool ffsel_copy_pad(uint64_t job, uint64_t i, uint64_t *status)
{
    MuxStream *s = ms_from_ost(ffsel_job(job)->mux->of.streams[i]);
    s->ost.filter->apad = av_strdup(s->apad);
    *status = s->ost.filter->apad ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}
bool ffsel_clear_pad(uint64_t job, uint64_t i)
{
    ms_from_ost(ffsel_job(job)->mux->of.streams[i])->apad = NULL;
    return true;
}
bool ffsel_empty_allowed(uint64_t job, uint64_t *allowed)
{
    *allowed = !!(ffsel_job(job)->mux->fc->oformat->flags & AVFMT_NOSTREAMS);
    return true;
}
bool ffsel_empty(uint64_t job, uint64_t *status)
{
    Muxer *mux = ffsel_job(job)->mux;
    av_dump_format(mux->fc, nb_output_files - 1, mux->fc->url, 1);
    av_log(mux, AV_LOG_ERROR, "Output file does not contain any stream\n");
    *status = (int64_t)AVERROR(EINVAL);
    return true;
}
