/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_mpa_mux.h"
#include "vive_mpa_header_fields.h"

typedef struct MpaMuxJob {
    AVFormatContext *s;
    AVPacket *packet;
} MpaMuxJob;

static MpaMuxJob *mpm(uint64_t raw) { return (MpaMuxJob *)(uintptr_t)raw; }
static MP3Context *mpm_priv(uint64_t raw) { return mpm(raw)->s->priv_data; }

bool ff_vive_mpm_stream(uint64_t raw, uint64_t i, uint64_t *kind, uint64_t *is_mp3)
{
    AVCodecParameters *par = mpm(raw)->s->streams[i]->codecpar;
    *kind = par->codec_type == AVMEDIA_TYPE_AUDIO ? 0 : par->codec_type == AVMEDIA_TYPE_VIDEO ? 1 : 2;
    *is_mp3 = par->codec_id == AV_CODEC_ID_MP3;
    return true;
}

bool ff_vive_mpm_report(uint64_t raw, uint64_t reason, uint64_t value)
{
    static const char *const messages[] = {
        "Invalid ID3v2 version requested: %d. Only 3, 4 or 0 (disabled) are allowed.\n",
        "Invalid audio stream. Exactly one MP3 audio stream is required.\n",
        "Only audio streams and pictures are allowed in MP3.\n", "No audio stream present.\n",
        "Attached pictures were requested, but the ID3v2 header is disabled.\n",
        "Not enough memory to buffer audio. Skipping picture streams\n",
        "Got more than one picture in stream %d, ignoring.\n",
        "No packets were sent for some of the attached pictures.\n",
    };
    av_log(mpm(raw)->s, reason < 5 ? AV_LOG_ERROR : AV_LOG_WARNING, messages[reason], (int)value);
    return true;
}

bool ff_vive_mpm_mime(uint64_t row, uint64_t *id)
{
    *id = ff_id3v2_mime_tags[row].id;
    return true;
}

bool ff_vive_mpm_begin_id3(uint64_t raw, uint64_t version, uint64_t *rc)
{
    AVFormatContext *s = mpm(raw)->s;
    MP3Context *mp3 = s->priv_data;
    ff_id3v2_start(&mp3->id3, s->pb, version, ID3v2_DEFAULT_MAGIC);
    *rc = ff_id3v2_write_metadata(s, &mp3->id3);
    return true;
}

bool ff_vive_mpm_end_id3(uint64_t raw)
{
    AVFormatContext *s = mpm(raw)->s;
    ff_id3v2_finish(&mpm_priv(raw)->id3, s->pb, s->metadata_header_padding);
    return true;
}

bool ff_vive_mpm_picture(uint64_t raw, uint64_t *rc)
{
    MpaMuxJob *job = mpm(raw);
    *rc = ff_id3v2_write_apic(job->s, &mpm_priv(raw)->id3, job->packet);
    return true;
}

bool ff_vive_mpm_pictures(uint64_t raw, uint64_t count)
{
    mpm_priv(raw)->pics_to_write = count;
    return true;
}

bool ff_vive_mpm_queue_put(uint64_t raw, uint64_t *rc)
{
    *rc = avpriv_packet_list_put(&mpm_priv(raw)->queue, mpm(raw)->packet, NULL, 0);
    return true;
}

bool ff_vive_mpm_queue_pop(uint64_t raw, uint64_t *found)
{
    MP3Context *mp3 = mpm_priv(raw);
    *found = mp3->queue.head != NULL;
    if (*found)
        avpriv_packet_list_get(&mp3->queue, ffformatcontext(mpm(raw)->s)->pkt);
    return true;
}

bool ff_vive_mpm_queue_release(uint64_t raw)
{
    av_packet_unref(ffformatcontext(mpm(raw)->s)->pkt);
    return true;
}

bool ff_vive_mpm_start_xing(uint64_t raw)
{
    AVFormatContext *s = mpm(raw)->s;
    MP3Context *mp3 = s->priv_data;
    AVStream *stream = s->streams[mp3->audio_stream_idx];
    AVCodecParameters *par = stream->codecpar;
    AVDictionaryEntry *enc;
    ViveMpaFields fields;
    AVIOContext *dyn;
    uint64_t why, header, offset, size;
    if (!(s->pb->seekable & AVIO_SEEKABLE_NORMAL) || !mp3->write_xing)
        return true;
    av_assert0(vive_mpa_mux_xing_plan(VIVE_MPA_HEADER_OBSERVER, par->sample_rate, par->ch_layout.nb_channels, par->bit_rate,
                                     (uint8_t *)&fields, sizeof(fields), &why, &header, &offset, &size));
    if (why) {
        if (why == 1) av_log(s, AV_LOG_WARNING, "Unsupported sample rate, not writing Xing header.\n");
        if (why == 2) av_log(s, AV_LOG_WARNING, "Unsupported number of channels, not writing Xing header.\n");
        return true;
    }
    mp3->xing_offset = offset;
    if (avio_open_dyn_buf(&dyn) < 0)
        return true;
    enc = av_dict_get(stream->metadata, "encoder", NULL, 0);
    uint8_t frame[MPA_MAX_CODED_FRAME_SIZE];
    av_assert0(vive_mpa_mux_xing_header(frame, size, header, offset, (const uint8_t *)(enc ? enc->value : NULL),
                                       enc ? strlen(enc->value) : 0, !!enc));
    avio_write(dyn, frame, size);
    mp3->size = size;
    mp3->want = 1;
    mp3->seen = mp3->pos = 0;
    mp3->xing_frame_size = avio_close_dyn_buf(dyn, &mp3->xing_frame);
    mp3->xing_frame_offset = avio_tell(s->pb);
    avio_write(s->pb, mp3->xing_frame, mp3->xing_frame_size);
    mp3->audio_size = mp3->xing_frame_size;
    return true;
}

bool ff_vive_mpm_crc(const uint8_t *data, size_t size, uint64_t initial, uint64_t *result)
{
    *result = av_crc(av_crc_get_table(AV_CRC_16_ANSI_LE), initial, data, size);
    return true;
}

bool ff_vive_mpm_audio(uint64_t raw, uint64_t queued, uint64_t *rc)
{
    AVFormatContext *s = mpm(raw)->s;
    MP3Context *mp3 = s->priv_data;
    AVPacket *pkt = queued ? ffformatcontext(s)->pkt : mpm(raw)->packet;
    ViveMpaFields fields;
    uint64_t parsed, initial, varied, discard;
#ifdef FILTER_VBR_HEADERS
    const int filter = 1;
#else
    const int filter = 0;
#endif
    *rc = 0;
    av_assert0(vive_mpa_mux_inspect(VIVE_MPA_HEADER_OBSERVER, pkt->data, pkt->size, (uint8_t *)&fields, sizeof(fields),
                                   mp3->initial_bitrate, mp3->has_variable_bitrate, 0, filter,
                                   &parsed, &initial, &varied, &discard));
    mp3->initial_bitrate = initial;
    mp3->has_variable_bitrate = varied;
    if (parsed == 2)
        av_log(s, AV_LOG_WARNING, "Audio packet of size %d (starting with %08"PRIX32"...) is invalid, writing it anyway.\n", pkt->size, AV_RB32(pkt->data));
    if (discard)
        return true;
    if (parsed && mp3->xing_offset) {
        uint64_t frames, size, want, seen, pos, crc, delay, padding;
        size_t side_size;
        const uint8_t *side = av_packet_get_side_data(pkt, AV_PKT_DATA_SKIP_SAMPLES, &side_size);
        av_assert0(vive_mpa_mux_xing_add((uint8_t *)mp3->bag, sizeof(mp3->bag), HAVE_BIGENDIAN,
                                        mp3->frames, mp3->size, mp3->want, mp3->seen, mp3->pos, pkt->size,
                                        &frames, &size, &want, &seen, &pos));
        mp3->frames = frames; mp3->size = size; mp3->want = want; mp3->seen = seen; mp3->pos = pos;
        mp3->audio_size += pkt->size;
        ff_vive_mpm_crc(pkt->data, pkt->size, mp3->audio_crc, &crc);
        mp3->audio_crc = crc;
        av_assert0(vive_mpa_mux_gapless(side, side_size, (uint32_t)mp3->delay, &delay, &padding));
        mp3->delay = delay;
        mp3->padding = padding;
    }
    *rc = ff_raw_write_packet(s, pkt);
    return true;
}

bool ff_vive_mpm_has_xing(uint64_t raw, uint64_t *present)
{
    *present = mpm_priv(raw)->xing_offset != 0;
    return true;
}

bool ff_vive_mpm_end_xing(uint64_t raw)
{
    AVFormatContext *s = mpm(raw)->s;
    MP3Context *mp3 = s->priv_data;
    AVCodecParameters *par = s->streams[0]->codecpar;
    const AVPacketSideData *sd = av_packet_side_data_get(par->coded_side_data, par->nb_coded_side_data,
                                                         AV_PKT_DATA_REPLAYGAIN);
    const AVReplayGain *rg = sd && sd->size >= sizeof(*rg) ? (const AVReplayGain *)sd->data : NULL;
    int64_t old = avio_tell(s->pb);
    uint64_t delay, padding;
    av_assert0(vive_mpa_mux_xing_finish(mp3->xing_frame, mp3->xing_frame_size,
                (const uint8_t *)mp3->bag, sizeof(mp3->bag), HAVE_BIGENDIAN, mp3->xing_offset,
                (uint32_t)mp3->frames, (uint32_t)mp3->size, mp3->pos, mp3->has_variable_bitrate,
                (uint32_t)mp3->delay, (uint32_t)mp3->padding, mp3->audio_size, mp3->audio_crc,
                !!rg, rg ? rg->track_peak : 0, rg ? (uint32_t)rg->track_gain : 0,
                rg ? (uint32_t)rg->album_gain : 0, &delay, &padding));
    if (mp3->delay != (int)delay)
        av_log(s, AV_LOG_WARNING, "Too many samples of initial padding.\n");
    if (mp3->padding != (int)padding)
        av_log(s, AV_LOG_WARNING, "Too many samples of trailing padding.\n");
    mp3->delay = delay;
    mp3->padding = padding;
    avio_seek(s->pb, mp3->xing_frame_offset, SEEK_SET);
    avio_write(s->pb, mp3->xing_frame, mp3->xing_frame_size);
    avio_seek(s->pb, old, SEEK_SET);
    return true;
}

bool ff_vive_mpm_metadata(uint64_t raw, uint64_t field, uint8_t *dst, size_t size, uint64_t *found)
{
    static const char *const keys[] = {"TIT2","TPE1","TALB","TYER","TDRC","TDAT","comment"};
    const AVDictionaryEntry *tag = av_dict_get(mpm(raw)->s->metadata, keys[field], NULL, 0);
    *found = !!tag;
    if (tag) av_strlcpy((char *)dst, tag->value, size);
    return true;
}

bool ff_vive_mpm_track(uint64_t raw, uint64_t *found, uint64_t *value)
{
    const AVDictionaryEntry *tag = av_dict_get(mpm(raw)->s->metadata, "TRCK", NULL, 0);
    *found = !!tag;
    *value = tag ? (uint32_t)atoi(tag->value) : 0;
    return true;
}

bool ff_vive_mpm_genre(uint64_t raw, uint64_t i, uint64_t *present, uint64_t *match)
{
    const AVDictionaryEntry *tag = av_dict_get(mpm(raw)->s->metadata, "TCON", NULL, 0);
    *present = !!tag && i <= ID3v1_GENRE_MAX;
    *match = *present && !av_strcasecmp(tag->value, ff_id3v1_genre_str[i]);
    return true;
}

bool ff_vive_mpm_write_tag(uint64_t raw)
{
    uint8_t tag[ID3v1_TAG_SIZE];
    uint64_t fields;
    av_assert0(vive_mpa_mux_id3v1(raw, tag, sizeof(tag), &fields));
    if (fields) avio_write(mpm(raw)->s->pb, tag, sizeof(tag));
    return true;
}

static int query_codec(enum AVCodecID id, int compliance)
{
    uint64_t supported;
    av_assert0(vive_mpa_mux_query(id, AV_CODEC_ID_MP3, AV_CODEC_ID_NONE, &supported));
    return (int)supported;
}

static int mp3_init(AVFormatContext *s)
{
    MpaMuxJob job = {s, NULL};
    MP3Context *mp3 = s->priv_data;
    uint64_t rc, audio, pictures;
    av_assert0(vive_mpa_mux_init((uintptr_t)&job, mp3->id3v2_version, s->nb_streams, &rc, &audio, &pictures));
    mp3->audio_stream_idx = (int)audio;
    mp3->pics_to_write = pictures;
    return (int)rc;
}

static int mp3_write_header(AVFormatContext *s)
{
    MpaMuxJob job = {s, NULL};
    MP3Context *mp3 = s->priv_data;
    uint64_t rc;
    return vive_mpa_mux_header((uintptr_t)&job, mp3->id3v2_version, mp3->pics_to_write, &rc)
        ? (int)rc : AVERROR_EXTERNAL;
}

static int mp3_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    MpaMuxJob job = {s, pkt};
    MP3Context *mp3 = s->priv_data;
    uint64_t rc;
    return vive_mpa_mux_packet((uintptr_t)&job, mp3->audio_stream_idx, pkt->stream_index,
            s->streams[pkt->stream_index]->nb_frames, mp3->pics_to_write, &rc) ? (int)rc : AVERROR_EXTERNAL;
}

static int mp3_write_trailer(AVFormatContext *s)
{
    MpaMuxJob job = {s, NULL};
    MP3Context *mp3 = s->priv_data;
    uint64_t rc;
    return vive_mpa_mux_trailer((uintptr_t)&job, mp3->pics_to_write, mp3->write_id3v1, &rc)
        ? (int)rc : AVERROR_EXTERNAL;
}
