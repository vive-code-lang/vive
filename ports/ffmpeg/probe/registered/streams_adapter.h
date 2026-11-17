/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFPROBE_VIVE_STREAMS_ADAPTER_H
#define FFPROBE_VIVE_STREAMS_ADAPTER_H
#include <streams_api.h>
#include <output_adapter.h>

typedef struct FFViveStream {
    AVTextFormatContext *out;
    AVFormatContext *format;
    InputStream *input;
    AVStream *stream;
    AVCodecParameters *par;
    int index, container;
    AVBPrint buf;
    char fourcc[AV_FOURCC_MAX_STRING_SIZE], scratch[128];
} FFViveStream;

static FFViveStream *ff_vive_stream_view(uint64_t handle)
{
    return (FFViveStream *)(uintptr_t)handle;
}

static AVTextFormatContext *ff_vive_stream_out(uint64_t handle)
{
    return (AVTextFormatContext *)(uintptr_t)handle;
}

bool ff_vive_stream_begin(uint64_t out, uint64_t section)
{
    avtext_print_section_header(ff_vive_stream_out(out), NULL, section);
    return true;
}

bool ff_vive_stream_end(uint64_t out)
{
    avtext_print_section_footer(ff_vive_stream_out(out));
    return true;
}

bool ff_vive_stream_disposition_name(uint64_t mask, uint64_t *name)
{
    *name = (uintptr_t)av_disposition_to_string((uint32_t)mask);
    return true;
}

bool ff_vive_stream_named_int(uint64_t out, uint64_t key, uint64_t value)
{
    avtext_print_integer(ff_vive_stream_out(out), (const char *)(uintptr_t)key, value, 0);
    return true;
}

bool ff_vive_stream_fields(uint64_t io, uint64_t *index, uint64_t *descriptor, uint64_t *name,
                           uint64_t *long_name, uint64_t *profile, uint64_t *known, uint64_t *media,
                           uint64_t *media_name, uint64_t *tag, uint64_t *tag_name)
{
    FFViveStream *r = ff_vive_stream_view(io);
    const AVCodecParameters *p = r->par;
    const AVCodecDescriptor *d = avcodec_descriptor_get(p->codec_id);
    *index = r->stream->index;
    *descriptor = d != NULL;
    *name = d ? (uintptr_t)d->name : 0;
    *long_name = d ? (uintptr_t)d->long_name : 0;
    *profile = p->profile;
    *known = p->profile != AV_PROFILE_UNKNOWN;
    *media = p->codec_type;
    *media_name = (uintptr_t)av_get_media_type_string(p->codec_type);
    *tag = p->codec_tag;
    *tag_name = (uintptr_t)av_fourcc_make_string(r->fourcc, p->codec_tag);
    return true;
}

bool ff_vive_stream_profile(uint64_t io, uint64_t *name)
{
    AVCodecParameters *p = ff_vive_stream_view(io)->par;
    *name = (uintptr_t)avcodec_profile_name(p->codec_id, p->profile);
    return true;
}

bool ff_vive_stream_hex(uint64_t io, uint64_t value, uint64_t digits, uint64_t *name)
{
    FFViveStream *r = ff_vive_stream_view(io);
    snprintf(r->scratch, sizeof(r->scratch), "0x%0*" PRIx32, (int)digits, (uint32_t)value);
    *name = (uintptr_t)r->scratch;
    return true;
}

bool ff_vive_stream_mime(uint64_t io, uint64_t *status, uint64_t *name)
{
    FFViveStream *r = ff_vive_stream_view(io);
    av_bprint_clear(&r->buf);
    *status = (int64_t)av_mime_codec_str(r->par, r->stream->avg_frame_rate, &r->buf);
    *name = (uintptr_t)r->buf.str;
    return true;
}

bool ff_vive_stream_geometry(uint64_t io, uint64_t *width, uint64_t *height, uint64_t *delay,
                             uint64_t *level, uint64_t *order)
{
    AVCodecParameters *p = ff_vive_stream_view(io)->par;
    *width = p->width; *height = p->height;
    *delay = p->video_delay; *level = p->level; *order = p->field_order;
    return true;
}

bool ff_vive_stream_coded(uint64_t io, uint64_t *width, uint64_t *height, uint64_t *refs)
{
    AVCodecContext *d = ff_vive_stream_view(io)->input->dec_ctx;
    *width = d->coded_width; *height = d->coded_height; *refs = d->refs;
    return true;
}

bool ff_vive_stream_analysis(uint64_t io, uint64_t *captions, uint64_t *grain)
{
    int i = ff_vive_stream_view(io)->stream->index;
    *captions = streams_with_closed_captions[i]; *grain = streams_with_film_grain[i];
    return true;
}

bool ff_vive_stream_aspect(uint64_t io, uint64_t *num, uint64_t *den)
{
    FFViveStream *r = ff_vive_stream_view(io);
    AVRational sar = av_guess_sample_aspect_ratio(r->format, r->stream, NULL);
    *num = sar.num; *den = sar.den;
    return true;
}

bool ff_vive_stream_reduce(uint64_t n, uint64_t d, uint64_t limit, uint64_t *num, uint64_t *den)
{
    AVRational result;
    av_reduce(&result.num, &result.den, (int64_t)n, (int64_t)d, limit);
    *num = result.num; *den = result.den;
    return true;
}

bool ff_vive_stream_pixel(uint64_t io, uint64_t *name)
{
    *name = (uintptr_t)av_get_pix_fmt_name(ff_vive_stream_view(io)->par->format);
    return true;
}

bool ff_vive_stream_swapped_pixel(uint64_t io, uint64_t *name)
{
    enum AVPixelFormat swapped = av_pix_fmt_swap_endianness(ff_vive_stream_view(io)->par->format);
    *name = (uintptr_t)av_get_pix_fmt_name(swapped);
    return true;
}

bool ff_vive_stream_chars(uint64_t a, uint64_t b, uint64_t index, uint64_t *left, uint64_t *right)
{
    *left = ((const uint8_t *)(uintptr_t)a)[index];
    *right = ((const uint8_t *)(uintptr_t)b)[index];
    return true;
}

bool ff_vive_stream_prefix(uint64_t io, uint64_t name, uint64_t length, uint64_t *value)
{
    FFViveStream *r = ff_vive_stream_view(io);
    memcpy(r->scratch, (const char *)(uintptr_t)name, length);
    r->scratch[length] = '\0';
    *value = (uintptr_t)r->scratch;
    return true;
}

bool ff_vive_stream_colors(uint64_t io, uint64_t *range, uint64_t *space, uint64_t *trc,
                           uint64_t *primaries, uint64_t *chroma)
{
    AVCodecParameters *p = ff_vive_stream_view(io)->par;
    *range = p->color_range == AVCOL_RANGE_UNSPECIFIED ? 0 : (uintptr_t)av_color_range_name(p->color_range);
    *space = p->color_space == AVCOL_SPC_UNSPECIFIED ? 0 : (uintptr_t)av_color_space_name(p->color_space);
    *trc = p->color_trc == AVCOL_TRC_UNSPECIFIED ? 0 : (uintptr_t)av_color_transfer_name(p->color_trc);
    *primaries = p->color_primaries == AVCOL_PRI_UNSPECIFIED ? 0 : (uintptr_t)av_color_primaries_name(p->color_primaries);
    *chroma = p->chroma_location == AVCHROMA_LOC_UNSPECIFIED ? 0 : (uintptr_t)av_chroma_location_name(p->chroma_location);
    return true;
}

bool ff_vive_stream_audio_fields(uint64_t io, uint64_t *format, uint64_t *rate, uint64_t *channels,
                                 uint64_t *specified, uint64_t *depth, uint64_t *padding)
{
    AVCodecParameters *p = ff_vive_stream_view(io)->par;
    *format = (uintptr_t)av_get_sample_fmt_name(p->format);
    *rate = p->sample_rate; *channels = p->ch_layout.nb_channels;
    *specified = p->ch_layout.order != AV_CHANNEL_ORDER_UNSPEC;
    *depth = av_get_bits_per_sample(p->codec_id); *padding = p->initial_padding;
    return true;
}

bool ff_vive_stream_layout(uint64_t io, uint64_t *name)
{
    FFViveStream *r = ff_vive_stream_view(io);
    av_channel_layout_describe(&r->par->ch_layout, r->scratch, sizeof(r->scratch));
    *name = (uintptr_t)r->scratch;
    return true;
}

bool ff_vive_stream_units(uint64_t *hertz, uint64_t *bps)
{
    *hertz = (uintptr_t)unit_hertz_str; *bps = (uintptr_t)unit_bit_per_second_str;
    return true;
}

bool ff_vive_stream_privates(uint64_t io, uint64_t *decoder, uint64_t *format)
{
    FFViveStream *r = ff_vive_stream_view(io);
    AVCodecContext *d = r->input->dec_ctx;
    *decoder = d && d->codec->priv_class ? (uintptr_t)d->priv_data : 0;
    *format = r->format->iformat->priv_class ? (uintptr_t)r->format->priv_data : 0;
    return true;
}

bool ff_vive_stream_option(uint64_t object, uint64_t previous, uint64_t *next, uint64_t *exported, uint64_t *key)
{
    const AVOption *opt = av_opt_next((void *)(uintptr_t)object, (const AVOption *)(uintptr_t)previous);
    *next = (uintptr_t)opt; *exported = opt && (opt->flags & AV_OPT_FLAG_EXPORT);
    *key = opt ? (uintptr_t)opt->name : 0;
    return true;
}

bool ff_vive_stream_option_value(uint64_t object, uint64_t key, uint64_t *status, uint64_t *value)
{
    uint8_t *str = NULL;
    *status = (int64_t)av_opt_get((void *)(uintptr_t)object, (const char *)(uintptr_t)key, 0, &str);
    *value = (uintptr_t)str;
    return true;
}

bool ff_vive_stream_named_text(uint64_t out, uint64_t key, uint64_t value, uint64_t validate, uint64_t *status)
{
    *status = (int64_t)avtext_print_string(ff_vive_stream_out(out), (const char *)(uintptr_t)key,
                                           (const char *)(uintptr_t)value,
                                           validate ? AV_TEXTFORMAT_PRINT_STRING_VALIDATE : 0);
    return true;
}

bool ff_vive_stream_free_option(uint64_t value)
{
    av_free((void *)(uintptr_t)value);
    return true;
}

bool ff_vive_stream_identity(uint64_t io, uint64_t *show_id, uint64_t *id)
{
    FFViveStream *r = ff_vive_stream_view(io);
    *show_id = !!(r->format->iformat->flags & AVFMT_SHOW_IDS); *id = r->stream->id;
    return true;
}

bool ff_vive_stream_rates(uint64_t io, uint64_t *rn, uint64_t *rd, uint64_t *an, uint64_t *ad,
                          uint64_t *tn, uint64_t *td)
{
    AVStream *s = ff_vive_stream_view(io)->stream;
    *rn = s->r_frame_rate.num; *rd = s->r_frame_rate.den;
    *an = s->avg_frame_rate.num; *ad = s->avg_frame_rate.den;
    *tn = s->time_base.num; *td = s->time_base.den;
    return true;
}

bool ff_vive_stream_timing(uint64_t io, uint64_t *start, uint64_t *duration, uint64_t *rate)
{
    FFViveStream *r = ff_vive_stream_view(io);
    *start = r->stream->start_time; *duration = r->stream->duration; *rate = r->par->bit_rate;
    return true;
}

bool ff_vive_stream_decoder_rate(uint64_t io, uint64_t *rate, uint64_t *bits)
{
    AVCodecContext *d = ff_vive_stream_view(io)->input->dec_ctx;
    *rate = d->rc_max_rate; *bits = d->bits_per_raw_sample;
    return true;
}

bool ff_vive_stream_counts(uint64_t io, uint64_t *frames, uint64_t *read_frames, uint64_t *read_packets)
{
    FFViveStream *r = ff_vive_stream_view(io);
    *frames = r->stream->nb_frames; *read_frames = nb_streams_frames[r->index]; *read_packets = nb_streams_packets[r->index];
    return true;
}

bool ff_vive_stream_unsigned_text(uint64_t out, const uint8_t *key, size_t key_size, uint64_t value)
{
    char tmp[32];
    snprintf(tmp, sizeof(tmp), "%" PRIu64, value);
    avtext_print_string(ff_vive_stream_out(out), (const char *)key, tmp, 0);
    return true;
}

bool ff_vive_stream_extra_size(uint64_t io, uint64_t *size)
{
    *size = ff_vive_stream_view(io)->par->extradata_size;
    return true;
}

bool ff_vive_stream_data(uint64_t io)
{
    FFViveStream *r = ff_vive_stream_view(io);
    avtext_print_data(r->out, "extradata", r->par->extradata, r->par->extradata_size);
    return true;
}

bool ff_vive_stream_data_hash(uint64_t io)
{
    FFViveStream *r = ff_vive_stream_view(io);
    avtext_print_data_hash(r->out, "extradata_hash", r->par->extradata, r->par->extradata_size);
    return true;
}

bool ff_vive_stream_sections(uint64_t io, uint64_t *header, uint64_t *disp, uint64_t *tags, uint64_t *sides)
{
    /* Indexed by the native top-level, program and stream-group embeddings. */
    static const SectionID role[][3] = {
        { SECTION_ID_STREAM, SECTION_ID_STREAM_DISPOSITION, SECTION_ID_STREAM_TAGS },
        { SECTION_ID_PROGRAM_STREAM, SECTION_ID_PROGRAM_STREAM_DISPOSITION, SECTION_ID_PROGRAM_STREAM_TAGS },
        { SECTION_ID_STREAM_GROUP_STREAM, SECTION_ID_STREAM_GROUP_STREAM_DISPOSITION, SECTION_ID_STREAM_GROUP_STREAM_TAGS },
    };
    const SectionID *entry = role[ff_vive_stream_view(io)->container];
    *header = entry[0]; *disp = entry[1]; *tags = entry[2]; *sides = SECTION_ID_STREAM_SIDE_DATA_LIST;
    return true;
}

bool ff_vive_stream_metadata(uint64_t io, uint64_t *mask, uint64_t *dict, uint64_t *sides)
{
    AVStream *s = ff_vive_stream_view(io)->stream;
    *mask = (uint32_t)s->disposition; *dict = (uintptr_t)s->metadata; *sides = s->codecpar->nb_coded_side_data;
    return true;
}

bool ff_vive_stream_tag(uint64_t dict, uint64_t previous, uint64_t *next, uint64_t *key, uint64_t *value)
{
    const AVDictionaryEntry *tag = av_dict_iterate((const AVDictionary *)(uintptr_t)dict,
                                                 (const AVDictionaryEntry *)(uintptr_t)previous);
    *next = (uintptr_t)tag; *key = tag ? (uintptr_t)tag->key : 0; *value = tag ? (uintptr_t)tag->value : 0;
    return true;
}

bool ff_vive_stream_side_data(uint64_t io, uint64_t index)
{
    FFViveStream *r = ff_vive_stream_view(io);
    print_pkt_side_data(r->out, r->par, &r->par->coded_side_data[index], SECTION_ID_STREAM_SIDE_DATA);
    return true;
}

bool ff_vive_stream_selected(uint64_t index, uint64_t *yes)
{
    *yes = selected_streams[index] != 0;
    return true;
}

static int show_stream(AVTextFormatContext *, AVFormatContext *, int, InputStream *, int);
bool ff_vive_stream_row(uint64_t out, uint64_t file, uint64_t index, uint64_t *status)
{
    InputFile *input = (InputFile *)(uintptr_t)file;
    *status = (int64_t)show_stream(ff_vive_stream_out(out), input->fmt_ctx, index, &input->streams[index], 0);
    return true;
}

static int ff_vive_project_stream(AVTextFormatContext *out, AVFormatContext *format, int index,
                                  InputStream *input, int container)
{
    FFViveStream r = { .out = out, .format = format, .input = input, .stream = input->st, .par = input->st->codecpar,
                       .index = index, .container = container };
    uint64_t status;
    av_bprint_init(&r.buf, 1, AV_BPRINT_SIZE_UNLIMITED);
    av_assert0(vive_ffprobe_stream_record((uintptr_t)out, (uintptr_t)&r, input->dec_ctx != NULL,
                                         do_bitexact, do_analyze_frames, do_read_frames, show_private_data,
                                         do_show_data, do_show_stream_disposition, do_show_stream_tags, &status));
    av_bprint_finalize(&r.buf, NULL);
    fflush(stdout);
    return (int64_t)status;
}
#endif
