/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "select_abi.h"
#include "group_titles.h"

static AVFormatContext *fs_ctx(uint64_t p) { return (AVFormatContext *)(uintptr_t)p; }
static AVStream *fs_stream(uint64_t p) { return (AVStream *)(uintptr_t)p; }
static AVProgram *fs_program(uint64_t p) { return (AVProgram *)(uintptr_t)p; }

bool ff_vive_fsel_counts(uint64_t ctx, uint64_t *streams, uint64_t *programs)
{
    AVFormatContext *s = fs_ctx(ctx);
    *streams = s->nb_streams;
    *programs = s->nb_programs;
    return true;
}

bool ff_vive_fsel_stream(uint64_t ctx, uint64_t index, uint64_t *handle)
{
    *handle = (uintptr_t)fs_ctx(ctx)->streams[index];
    return true;
}

bool ff_vive_fsel_program(uint64_t ctx, uint64_t index, uint64_t *handle)
{
    *handle = (uintptr_t)fs_ctx(ctx)->programs[index];
    return true;
}

bool ff_vive_fsel_details(uint64_t program, uint64_t *id, uint64_t *members)
{
    AVProgram *p = fs_program(program);
    *id = p->id;
    *members = p->nb_stream_indexes;
    return true;
}

bool ff_vive_fsel_member(uint64_t program, uint64_t index, uint64_t *stream_index)
{
    *stream_index = fs_program(program)->stream_index[index];
    return true;
}

bool ff_vive_fsel_new_program(uint64_t ctx, uint64_t id)
{
    av_log(fs_ctx(ctx), AV_LOG_TRACE, "new_program: id=0x%04x\n", (int)id);
    return true;
}

bool ff_vive_fsel_allocate(uint64_t *program)
{
    *program = (uintptr_t)av_mallocz(sizeof(AVProgram));
    return true;
}

bool ff_vive_fsel_publish(uint64_t ctx, uint64_t program, uint64_t *status)
{
    AVFormatContext *s = fs_ctx(ctx);
    *status = av_dynarray_add_nofree(&s->programs, (int *)&s->nb_programs, fs_program(program));
    return true;
}

bool ff_vive_fsel_free(uint64_t program)
{
    av_free(fs_program(program));
    return true;
}

bool ff_vive_fsel_init(uint64_t program, uint64_t id, uint64_t discard, uint64_t version, uint64_t missing, uint64_t wrap)
{
    AVProgram *p = fs_program(program);
    p->id = id;
    p->discard = (int)discard;
    p->pmt_version = (int)version;
    p->pts_wrap_reference = p->start_time = p->end_time = (int64_t)missing;
    p->pts_wrap_behavior = wrap;
    return true;
}

bool ff_vive_fsel_invalid_index(uint64_t ctx, uint64_t index)
{
    av_log(fs_ctx(ctx), AV_LOG_ERROR, "stream index %d is not valid\n", (int)index);
    return true;
}

bool ff_vive_fsel_grow(uint64_t program, uint64_t count, uint64_t *entries)
{
    *entries = (uintptr_t)av_realloc_array(fs_program(program)->stream_index, (unsigned)count, sizeof(unsigned));
    return true;
}

bool ff_vive_fsel_append(uint64_t program, uint64_t entries, uint64_t count, uint64_t stream_index)
{
    AVProgram *p = fs_program(program);
    p->stream_index = (unsigned *)(uintptr_t)entries;
    p->stream_index[count] = stream_index;
    p->nb_stream_indexes = (unsigned)count + 1;
    return true;
}

bool ff_vive_fsel_selection(uint64_t stream, uint64_t *media, uint64_t *codec, uint64_t *disposition, uint64_t *frames, uint64_t *discard)
{
    AVStream *st = fs_stream(stream);
    *media = st->codecpar->codec_type;
    *codec = st->codecpar->codec_id;
    *disposition = st->disposition;
    *frames = ffstream(st)->codec_info_nb_frames;
    *discard = st->discard;
    return true;
}

bool ff_vive_fsel_format(uint64_t stream, uint64_t *width, uint64_t *height, uint64_t *rate, uint64_t *channels, uint64_t *bitrate)
{
    const AVCodecParameters *par = fs_stream(stream)->codecpar;
    *width = par->width;
    *height = par->height;
    *rate = par->sample_rate;
    *channels = par->ch_layout.nb_channels;
    *bitrate = par->bit_rate;
    return true;
}

bool ff_vive_fsel_overrides(uint64_t ctx, uint64_t *video, uint64_t *audio, uint64_t *subtitle)
{
    AVFormatContext *s = fs_ctx(ctx);
    *video = (uintptr_t)s->video_codec;
    *audio = (uintptr_t)s->audio_codec;
    *subtitle = (uintptr_t)s->subtitle_codec;
    return true;
}

bool ff_vive_fsel_lookup(uint64_t codec, uint64_t *handle)
{
    *handle = (uintptr_t)avcodec_find_decoder(codec);
    return true;
}

bool ff_vive_fsel_errors(uint64_t *no_stream, uint64_t *no_decoder)
{
    *no_stream = AVERROR_STREAM_NOT_FOUND;
    *no_decoder = AVERROR_DECODER_NOT_FOUND;
    return true;
}

const char *avformat_stream_group_name(enum AVStreamGroupParamsType kind)
{
    uint64_t index;
    return vive_format_select_group_name(kind, FF_ARRAY_ELEMS(format_group_titles), &index)
           ? format_group_titles[index] : NULL;
}

AVProgram *av_new_program(AVFormatContext *s, int id)
{
    uint64_t result;
    return vive_format_select_program((uintptr_t)s, id, &result) ? fs_program(result) : NULL;
}

void av_program_add_stream_index(AVFormatContext *s, int id, unsigned index)
{
    vive_format_select_add((uintptr_t)s, id, index);
}

AVProgram *av_find_program_from_stream(AVFormatContext *s, AVProgram *last, int index)
{
    uint64_t result;
    return vive_format_select_next_program((uintptr_t)s, (uintptr_t)last, (unsigned)index, &result)
           ? fs_program(result) : NULL;
}

int av_find_default_stream_index(AVFormatContext *s)
{
    uint64_t result;
    return vive_format_select_default_stream((uintptr_t)s, &result) ? (int)result : -1;
}

int av_find_best_stream(AVFormatContext *s, enum AVMediaType media, int wanted,
                        int related, const AVCodec **decoder, int flags)
{
    uint64_t index, codec;
    if (!vive_format_select_best((uintptr_t)s, media, wanted, related, !!decoder, &index, &codec))
        return AVERROR_INVALIDDATA;
    if (decoder)
        *decoder = (const AVCodec *)(uintptr_t)codec;
    return (int)index;
}

const AVCodec *ff_find_decoder(AVFormatContext *s, const AVStream *st, enum AVCodecID id)
{
    uint64_t result;
    return vive_format_select_decoder((uintptr_t)s, (uintptr_t)st, id, &result)
           ? (const AVCodec *)(uintptr_t)result : NULL;
}
