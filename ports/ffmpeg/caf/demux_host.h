/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "input_abi.h"

typedef struct CafInput {
    AVFormatContext *format;
    AVStream *stream;
    uint8_t preamble[12];
    char key[32], value[1024];
} CafInput;

static CafInput *caf_input(uint64_t handle) { return (CafInput *)(uintptr_t)handle; }
static CafContext *caf_private(uint64_t job) { return caf_input(job)->format->priv_data; }

bool ff_vive_cafd_uint(uint64_t job, uint64_t width, uint64_t *value)
{
    AVIOContext *pb = caf_input(job)->format->pb;
    switch (width) {
    case 1: *value = avio_r8(pb); break;
    case 3: *value = avio_rb24(pb); break;
    case 4: *value = avio_rb32(pb); break;
    default: *value = avio_rb64(pb);
    }
    return true;
}

bool ff_vive_cafd_tell(uint64_t job, uint64_t *value)
{
    *value = avio_tell(caf_input(job)->format->pb);
    return true;
}

bool ff_vive_cafd_eof(uint64_t job, uint64_t *value)
{
    *value = !!avio_feof(caf_input(job)->format->pb);
    return true;
}

bool ff_vive_cafd_seekable(uint64_t job, uint64_t *value)
{
    *value = caf_input(job)->format->pb->seekable & AVIO_SEEKABLE_NORMAL;
    return true;
}

bool ff_vive_cafd_seek(uint64_t job, uint64_t offset)
{
    avio_seek(caf_input(job)->format->pb, (int64_t)offset, SEEK_SET);
    return true;
}

bool ff_vive_cafd_skip(uint64_t job, uint64_t count)
{
    avio_skip(caf_input(job)->format->pb, (int64_t)count);
    return true;
}

bool ff_vive_cafd_error(uint64_t job, uint64_t *error)
{
    *error = caf_input(job)->format->pb->error;
    return true;
}

bool ff_vive_cafd_log(uint64_t job, uint64_t reason, uint64_t arg, uint64_t size)
{
    AVFormatContext *s = caf_input(job)->format;
    static const char *const errors[] = {
        "invalid AAC magic cookie", "invalid ALAC magic cookie", "failed to read preamble",
        "failed to read kuki header", "failed to read new kuki header", "invalid FLAC magic cookie",
        "unknown FLAC magic cookie", "failed to read FLAC magic cookie", "unknown dfLa version",
        "failed to read FLAC metadata block header", "STREAMINFO must be first FLACMetadataBlock",
    };
    if (reason < FF_ARRAY_ELEMS(errors)) {
        av_log(s, AV_LOG_ERROR, "%s\n", errors[reason]);
        return true;
    }
    switch (reason) {
    case 11: av_log(s, AV_LOG_WARNING, "non-STREAMINFO FLACMetadataBlock(s) ignored\n"); break;
    case 12: avpriv_request_sample(s, "multichannel Opus in CAF"); break;
    case 13: av_log(s, AV_LOG_ERROR, "desc chunk not present\n"); break;
    case 14: av_log(s, AV_LOG_WARNING, "skipping CAF chunk: %08"PRIX32" (%s), size %"PRId64"\n",
                    (uint32_t)arg, av_fourcc2str(av_bswap32((uint32_t)arg)), (int64_t)size); break;
    case 15: av_log(s, AV_LOG_ERROR, "Overflow during bit rate calculation %d * 8 * %"PRId64"\n",
                    (int)arg, (int64_t)size); break;
    case 16: av_log(s, AV_LOG_ERROR, "Missing packet table. It is required when block size or frame size are variable.\n"); break;
    }
    return true;
}

bool ff_vive_cafd_new(uint64_t job, uint64_t *made)
{
    CafInput *in = caf_input(job);
    in->stream = avformat_new_stream(in->format, NULL);
    *made = !!in->stream;
    if (in->stream)
        in->stream->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    return true;
}

bool ff_vive_cafd_first(uint64_t job)
{
    CafInput *in = caf_input(job);
    in->stream = in->format->streams[0];
    return true;
}

bool ff_vive_cafd_rate(uint64_t job, uint64_t hz)
{
    caf_input(job)->stream->codecpar->sample_rate = hz;
    return true;
}

bool ff_vive_cafd_tag(uint64_t job, uint64_t tag)
{
    caf_input(job)->stream->codecpar->codec_tag = tag;
    return true;
}

bool ff_vive_cafd_block(uint64_t job, uint64_t bytes)
{
    caf_private(job)->bytes_per_packet = bytes;
    caf_input(job)->stream->codecpar->block_align = bytes;
    return true;
}

bool ff_vive_cafd_frames(uint64_t job, uint64_t frames, uint64_t frame_size)
{
    caf_private(job)->frames_per_packet = frames;
    caf_input(job)->stream->codecpar->frame_size = frame_size;
    return true;
}

bool ff_vive_cafd_channels(uint64_t job, uint64_t channels)
{
    caf_input(job)->stream->codecpar->ch_layout.nb_channels = channels;
    return true;
}

bool ff_vive_cafd_bits(uint64_t job, uint64_t bits)
{
    caf_input(job)->stream->codecpar->bits_per_coded_sample = bits;
    return true;
}

bool ff_vive_cafd_bitrate(uint64_t job, uint64_t rate)
{
    caf_input(job)->stream->codecpar->bit_rate = rate;
    return true;
}

bool ff_vive_cafd_pcm(uint64_t job, uint64_t bits, uint64_t flags)
{
    caf_input(job)->stream->codecpar->codec_id = ff_mov_get_lpcm_codec_id(bits, flags);
    return true;
}

bool ff_vive_cafd_codec(uint64_t job, uint64_t tag)
{
    caf_input(job)->stream->codecpar->codec_id = ff_codec_get_id(ff_codec_caf_tags, tag);
    return true;
}

bool ff_vive_cafd_data(uint64_t job, uint64_t start, uint64_t size)
{
    CafContext *caf = caf_private(job);
    caf->data_start = start;
    caf->data_size = size;
    return true;
}

bool ff_vive_cafd_window(uint64_t job, uint64_t *start, uint64_t *size)
{
    CafContext *caf = caf_private(job);
    *start = caf->data_start;
    *size = caf->data_size;
    return true;
}

bool ff_vive_cafd_chan(uint64_t job, uint64_t size, uint64_t *result)
{
    CafInput *in = caf_input(job);
    *result = ff_mov_read_chan(in->format, in->format->pb, in->stream, (int64_t)size);
    return true;
}

bool ff_vive_cafd_pakt(uint64_t job, uint64_t size, uint64_t *result)
{
    *result = read_pakt_chunk(caf_input(job)->format, (int64_t)size);
    return true;
}

bool ff_vive_cafd_summary(uint64_t job, uint64_t *bytes, uint64_t *frames, uint64_t *entries,
                          uint64_t *duration, uint64_t *rate)
{
    CafContext *caf = caf_private(job);
    AVStream *st = caf_input(job)->stream;
    *bytes = caf->bytes_per_packet;
    *frames = caf->frames_per_packet;
    *entries = ffstream(st)->nb_index_entries;
    *duration = st->duration;
    *rate = st->codecpar->sample_rate;
    return true;
}

bool ff_vive_cafd_count(uint64_t job, uint64_t frames)
{
    caf_input(job)->stream->nb_frames = frames;
    return true;
}

bool ff_vive_cafd_time_base(uint64_t job, uint64_t rate)
{
    AVStream *st = caf_input(job)->stream;
    avpriv_set_pts_info(st, 64, 1, rate);
    st->start_time = 0;
    return true;
}

bool ff_vive_cafd_intra(uint64_t job, uint64_t *intra)
{
    *intra = !!ff_is_intra_only(caf_input(job)->stream->codecpar->codec_id);
    return true;
}

bool ff_vive_cafd_parse_headers(uint64_t job)
{
    ffstream(caf_input(job)->stream)->need_parsing = AVSTREAM_PARSE_HEADERS;
    return true;
}

#include "metadata_host.h"

static int probe(const AVProbeData *p)
{
    uint64_t score;
    /* FFmpeg guarantees a zero-filled AVPROBE_PADDING_SIZE tail. */
    return vive_caf_demux_probe(p->buf, 20, &score) ? (int)score : 0;
}

static int read_header(AVFormatContext *s)
{
    CafInput in = { .format = s };
    uint64_t status;
    return vive_caf_demux_header((uintptr_t)&in, AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME,
                                 AVERROR(ENOMEM), AV_INPUT_BUFFER_PADDING_SIZE, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}
