/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_tracks.h"

typedef struct MkvTracks {
    AVFormatContext *s;
    MatroskaDemuxContext *m;
    MatroskaTrack *track;
    char *key;
    int offset;
} MkvTracks;

static MkvTracks *mkv_t(uint64_t h) { return (MkvTracks *)(uintptr_t)h; }

bool ff_vive_mkv_t_select(uint64_t h, uint64_t i, uint64_t *kind, uint64_t *prefix)
{
    MkvTracks *p = mkv_t(h);
    p->track = &((MatroskaTrack *)p->m->tracks.elem)[i];
    p->key = NULL;
    p->offset = 0;
    *kind = p->track->type;
    *prefix = p->track->codec_id ? (unsigned char)p->track->codec_id[0] : 256;
    return true;
}

bool ff_vive_mkv_t_log(uint64_t h, uint64_t event)
{
    MkvTracks *p = mkv_t(h);
    MatroskaTrack *t = p->track;
    switch (event) {
    case 0: av_log(p->s, AV_LOG_INFO, "Unknown or unsupported track type %"PRIu64"\n", t->type); break;
    case 1: av_log(p->s, AV_LOG_INFO, "Inconsistent track type\n"); break;
    case 2: av_log(p->s, AV_LOG_WARNING, "Invalid sample rate %f, defaulting to 8000 instead.\n", t->audio.samplerate); break;
    case 3: av_log(p->s, AV_LOG_WARNING, "Invalid frame rate %e. Cannot calculate default duration.\n", t->video.frame_rate); break;
    case 4:
        av_log(p->s, AV_LOG_ERROR, "Invalid coded dimensions %"PRId64"x%"PRId64" [%"PRId64", %"PRId64", %"PRId64", %"PRId64"].\n",
               t->video.pixel_width, t->video.pixel_height, t->video.pixel_cropl, t->video.pixel_cropr, t->video.pixel_cropt, t->video.pixel_cropb); break;
    case 5: av_log(p->s, AV_LOG_WARNING, "Track TimestampScale too small %f, assuming 1.0.\n", t->time_scale); break;
    case 6: av_log(p->s, AV_LOG_INFO, "Unknown/unsupported AVCodecID %s.\n", t->codec_id); break;
    }
    return true;
}

bool ff_vive_mkv_t_rates(uint64_t h, uint64_t *input, uint64_t *output)
{
    const MatroskaTrackAudio *a = &mkv_t(h)->track->audio;
    *input = av_double2int(a->samplerate);
    *output = av_double2int(a->out_samplerate);
    return true;
}

bool ff_vive_mkv_t_rate(uint64_t h, uint64_t bits)
{
    mkv_t(h)->track->audio.samplerate = av_int2double(bits);
    return true;
}

bool ff_vive_mkv_t_out_rate(uint64_t h, uint64_t bits)
{
    mkv_t(h)->track->audio.out_samplerate = av_int2double(bits);
    return true;
}

bool ff_vive_mkv_t_fps(uint64_t h, uint64_t *duration, uint64_t *bits)
{
    const MatroskaTrack *t = mkv_t(h)->track;
    *duration = t->default_duration;
    *bits = av_double2int(t->video.frame_rate);
    return true;
}

bool ff_vive_mkv_t_duration(uint64_t h, uint64_t ns)
{
    mkv_t(h)->track->default_duration = ns;
    return true;
}

bool ff_vive_mkv_t_geometry(uint64_t h,
        uint64_t *w, uint64_t *height, uint64_t *left, uint64_t *right, uint64_t *top, uint64_t *bottom)
{
    const MatroskaTrackVideo *row = &mkv_t(h)->track->video;
    *w = row->pixel_width;
    *height = row->pixel_height;
    *left = row->pixel_cropl;
    *right = row->pixel_cropr;
    *top = row->pixel_cropt;
    *bottom = row->pixel_cropb;
    return true;
}

bool ff_vive_mkv_t_display(uint64_t h, uint64_t *unit, uint64_t *w, uint64_t *height)
{
    const MatroskaTrackVideo *row = &mkv_t(h)->track->video;
    *unit = row->display_unit;
    *w = row->display_width;
    *height = row->display_height;
    return true;
}

bool ff_vive_mkv_t_shape(uint64_t h, uint64_t w, uint64_t height, uint64_t dw, uint64_t dh)
{
    MatroskaTrackVideo *row = &mkv_t(h)->track->video;
    row->cropped_width = w;
    row->cropped_height = height;
    row->display_width = dw;
    row->display_height = dh;
    return true;
}

bool ff_vive_mkv_t_encoding(uint64_t h, uint64_t *status)
{
    MkvTracks *p = mkv_t(h);
    MatroskaTrack *t = p->track;
    *status = matroska_parse_content_encodings(t->encodings.elem, t->encodings.nb_elem, t, &p->key, p->s);
    return true;
}

bool ff_vive_mkv_t_catalog(uint64_t h, uint64_t row, uint64_t *codec, uint64_t *matched)
{
    const CodecTags *entry = &ff_mkv_codec_tags[row];
    *codec = entry->id;
    *matched = entry->id && av_strstart(mkv_t(h)->track->codec_id, entry->str, NULL);
    return true;
}

bool ff_vive_mkv_t_new(uint64_t h, uint64_t id, uint64_t *acquired)
{
    MkvTracks *p = mkv_t(h);
    AVStream *st = p->track->stream = avformat_new_stream(p->s, NULL);
    *acquired = !!st;
    if (st) st->codecpar->codec_id = id;
    return true;
}

bool ff_vive_mkv_t_free_key(uint64_t h)
{
    av_free(mkv_t(h)->key);
    return true;
}

bool ff_vive_mkv_t_flags(uint64_t h,
        uint64_t *standard, uint64_t *forced, uint64_t *comment, uint64_t *hearing, uint64_t *visual, uint64_t *count, uint64_t *original)
{
    const MatroskaTrack *row = mkv_t(h)->track;
    *standard = row->flag_default;
    *forced = row->flag_forced;
    *comment = row->flag_comment;
    *hearing = row->flag_hearingimpaired;
    *visual = row->flag_visualimpaired;
    *count = row->flag_original.count;
    *original = row->flag_original.el.u;
    return true;
}

bool ff_vive_mkv_t_flags_write(uint64_t h, uint64_t flags)
{
    mkv_t(h)->track->stream->disposition |= flags;
    return true;
}

bool ff_vive_mkv_t_metadata(uint64_t h)
{
    MkvTracks *p = mkv_t(h);
    MatroskaTrack *t = p->track;
    AVDictionary **dict = &t->stream->metadata;
    uint64_t und;
    if (p->key) av_dict_set(dict, "enc_key_id", p->key, AV_DICT_DONT_STRDUP_VAL);
    if (!vive_mkv_tracks_und((const uint8_t *)t->language, strlen(t->language), &und)) return false;
    if (!und) av_dict_set(dict, "language", t->language, 0);
    av_dict_set(dict, "title", t->name, 0);
    return true;
}

bool ff_vive_mkv_t_clocks(uint64_t h, uint64_t *unit, uint64_t *bits)
{
    MkvTracks *p = mkv_t(h);
    *unit = p->m->time_scale;
    *bits = av_double2int(p->track->time_scale);
    return true;
}

bool ff_vive_mkv_t_fix_scale(uint64_t h)
{
    mkv_t(h)->track->time_scale = 1.0;
    return true;
}

bool ff_vive_mkv_t_set_clock(uint64_t h, uint64_t numerator)
{
    MatroskaTrack *t = mkv_t(h)->track;
    avpriv_set_pts_info(t->stream, 64, numerator, 1000000000);
    t->codec_delay_in_track_tb = av_rescale_q(t->codec_delay, (AVRational){1,1000000000}, t->stream->time_base);
    return true;
}

bool ff_vive_mkv_t_is_webvtt(uint64_t h, uint64_t *webvtt)
{
    *webvtt = mkv_t(h)->track->stream->codecpar->codec_id == AV_CODEC_ID_WEBVTT;
    return true;
}

bool ff_vive_mkv_t_audio(uint64_t h, uint64_t *status)
{
    MkvTracks *p = mkv_t(h);
    AVStream *st = p->track->stream;
    *status = mka_parse_audio(p->track, st, st->codecpar, p->m, p->s, &p->offset);
    return true;
}

bool ff_vive_mkv_t_video(uint64_t h, uint64_t *status)
{
    MkvTracks *p = mkv_t(h);
    AVStream *st = p->track->stream;
    *status = mkv_parse_video(p->track, st, st->codecpar, p->m, &p->offset);
    return true;
}

bool ff_vive_mkv_t_subtitles(uint64_t h, uint64_t *status)
{
    MkvTracks *p = mkv_t(h);
    AVStream *st = p->track->stream;
    int rc = mkv_parse_subtitle_codec(p->track, st, st->codecpar, p->m);
    *status = rc;
    if (rc >= 0) {
        st->codecpar->codec_type = AVMEDIA_TYPE_SUBTITLE;
        if (p->track->flag_textdescriptions) st->disposition |= AV_DISPOSITION_DESCRIPTIONS;
    }
    return true;
}

bool ff_vive_mkv_t_extra(uint64_t h, uint64_t *known, uint64_t *present, uint64_t *end, uint64_t *offset)
{
    MkvTracks *p = mkv_t(h);
    AVCodecParameters *par = p->track->stream->codecpar;
    *known = par->codec_id != AV_CODEC_ID_NONE;
    *present = !!par->extradata;
    *end = p->track->codec_priv.size;
    *offset = p->offset;
    return true;
}

bool ff_vive_mkv_t_copy_extra(uint64_t h, uint64_t offset, uint64_t size, uint64_t *status)
{
    MatroskaTrack *t = mkv_t(h)->track;
    AVCodecParameters *par = t->stream->codecpar;
    int rc = ff_alloc_extradata(par, size);
    *status = rc;
    return rc < 0 || vive_mkv_tracks_copy(t->codec_priv.data + offset, size, par->extradata, size);
}

bool ff_vive_mkv_t_mappings(uint64_t h, uint64_t *status)
{
    MkvTracks *p = mkv_t(h);
    *status = mkv_parse_block_addition_mappings(p->s, p->track->stream, p->track);
    return true;
}
