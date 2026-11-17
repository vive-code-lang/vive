/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_RECORDS_ADAPTER_H
#define VIVE_FFPROBE_RECORDS_ADAPTER_H
#include "records_api.h"

static void print_frame_side_data(AVTextFormatContext *, const AVFrame *, const AVStream *);

#define FF_VIVE_RECORD_OPEN(function, section)                           \
bool function(uint64_t out)                                              \
{                                                                        \
    avtext_print_section_header(ff_vive_field_context(out), NULL, section); \
    return true;                                                         \
}
FF_VIVE_RECORD_OPEN(ff_vive_record_packet_section, SECTION_ID_PACKET)
FF_VIVE_RECORD_OPEN(ff_vive_record_frame_section, SECTION_ID_FRAME)
FF_VIVE_RECORD_OPEN(ff_vive_record_subtitle_section, SECTION_ID_SUBTITLE)
FF_VIVE_RECORD_OPEN(ff_vive_record_sides_section, SECTION_ID_PACKET_SIDE_DATA_LIST)
#undef FF_VIVE_RECORD_OPEN

bool ff_vive_record_close_section(uint64_t out)
{ avtext_print_section_footer(ff_vive_field_context(out)); return true; }

bool ff_vive_record_flush(uint64_t out)
{ fflush(stdout); return true; }

bool ff_vive_record_media_name(uint64_t media, uint64_t *address)
{ *address = (uintptr_t)av_get_media_type_string((enum AVMediaType)media); return true; }

bool ff_vive_record_packet_flag_text(uint64_t out, uint64_t first, uint64_t second, uint64_t third)
{
    const char flags[] = { (char)first, (char)second, (char)third, 0 };
    avtext_print_string(ff_vive_field_context(out), "flags", flags, 0);
    return true;
}

bool ff_vive_record_packet_data(uint64_t out, uint64_t packet)
{
    const AVPacket *p = (const AVPacket *)(uintptr_t)packet;
    avtext_print_data(ff_vive_field_context(out), "data", p->data, p->size);
    return true;
}

bool ff_vive_record_packet_hash(uint64_t out, uint64_t packet)
{
    const AVPacket *p = (const AVPacket *)(uintptr_t)packet;
    avtext_print_data_hash(ff_vive_field_context(out), "data_hash", p->data, p->size);
    return true;
}

bool ff_vive_record_packet_metadata(uint64_t packet, uint64_t *address, uint64_t *bytes)
{
    size_t size;
    *address = (uintptr_t)av_packet_get_side_data((const AVPacket *)(uintptr_t)packet, AV_PKT_DATA_STRINGS_METADATA, &size);
    *bytes = size;
    return true;
}

bool ff_vive_record_unpack(uint64_t address, uint64_t size, uint64_t *success, uint64_t *result)
{
    AVDictionary *dict = NULL;
    *success = av_packet_unpack_dictionary((const uint8_t *)(uintptr_t)address, size, &dict) >= 0;
    *result = (uintptr_t)dict;
    return true;
}

bool ff_vive_record_packet_tags(uint64_t out, uint64_t dict)
{ show_tags(ff_vive_field_context(out), (AVDictionary *)(uintptr_t)dict, SECTION_ID_PACKET_TAGS); return true; }

bool ff_vive_record_release_dict(uint64_t address)
{
    AVDictionary *dict = (AVDictionary *)(uintptr_t)address;
    av_dict_free(&dict);
    return true;
}

bool ff_vive_record_packet_side(uint64_t out, uint64_t packet, uint64_t stream, uint64_t index)
{
    const AVPacket *p = (const AVPacket *)(uintptr_t)packet;
    const AVStream *st = (const AVStream *)(uintptr_t)stream;
    print_pkt_side_data(ff_vive_field_context(out), st->codecpar, &p->side_data[index], SECTION_ID_PACKET_SIDE_DATA);
    return true;
}

bool ff_vive_record_video(uint64_t frame, uint64_t *width, uint64_t *height, uint64_t *top, uint64_t *bottom,
                          uint64_t *left, uint64_t *right, uint64_t *format, uint64_t *picture, uint64_t *repeat)
{
    const AVFrame *f = (const AVFrame *)(uintptr_t)frame;
    *width = f->width; *height = f->height;
    *top = f->crop_top; *bottom = f->crop_bottom; *left = f->crop_left; *right = f->crop_right;
    *format = (int64_t)f->format; *picture = f->pict_type; *repeat = (int64_t)f->repeat_pict;
    return true;
}

bool ff_vive_record_colors(uint64_t frame, uint64_t *range, uint64_t *space, uint64_t *primaries,
                           uint64_t *transfer, uint64_t *chroma, uint64_t *alpha)
{
    const AVFrame *f = (const AVFrame *)(uintptr_t)frame;
    *range = f->color_range; *space = f->colorspace; *primaries = f->color_primaries;
    *transfer = f->color_trc; *chroma = f->chroma_location; *alpha = f->alpha_mode;
    return true;
}

bool ff_vive_record_pixel_name(uint64_t format, uint64_t *address)
{ *address = (uintptr_t)av_get_pix_fmt_name((enum AVPixelFormat)format); return true; }

bool ff_vive_record_swapped_pixel(uint64_t format, uint64_t *other)
{ *other = (int64_t)av_pix_fmt_swap_endianness((enum AVPixelFormat)format); return true; }

bool ff_vive_record_pixel_prefix(uint64_t out, uint64_t first, uint64_t second)
{
    const char *a = (const char *)(uintptr_t)first, *b = (const char *)(uintptr_t)second;
    char text[128];
    uint64_t used;
    av_assert0(vive_ffprobe_record_prefix((const uint8_t *)a, strlen(a), (const uint8_t *)b, strlen(b),
                                          sizeof(text) - 1, &used));
    memcpy(text, a, used);
    text[used] = 0;
    avtext_print_string(ff_vive_field_context(out), "pix_fmt", text, 0);
    return true;
}

bool ff_vive_record_aspect(uint64_t format, uint64_t stream, uint64_t frame, uint64_t *num, uint64_t *den)
{
    AVRational sar = av_guess_sample_aspect_ratio((AVFormatContext *)(uintptr_t)format,
                                                   (AVStream *)(uintptr_t)stream, (AVFrame *)(uintptr_t)frame);
    *num = (int64_t)sar.num; *den = (int64_t)sar.den;
    return true;
}

bool ff_vive_record_picture_char(uint64_t picture, uint64_t *ch)
{ *ch = av_get_picture_type_char((enum AVPictureType)picture); return true; }

bool ff_vive_record_audio(uint64_t frame, uint64_t *format, uint64_t *samples, uint64_t *channels, uint64_t *order)
{
    const AVFrame *f = (const AVFrame *)(uintptr_t)frame;
    *format = (int64_t)f->format; *samples = f->nb_samples;
    *channels = f->ch_layout.nb_channels; *order = f->ch_layout.order;
    return true;
}

bool ff_vive_record_sample_name(uint64_t format, uint64_t *address)
{ *address = (uintptr_t)av_get_sample_fmt_name((enum AVSampleFormat)format); return true; }

bool ff_vive_record_layout_text(uint64_t out, uint64_t frame)
{
    const AVFrame *f = (const AVFrame *)(uintptr_t)frame;
    char layout[128];
    av_channel_layout_describe(&f->ch_layout, layout, sizeof(layout));
    avtext_print_string(ff_vive_field_context(out), "channel_layout", layout, 0);
    return true;
}

#define FF_VIVE_COLOR_NAME(function, lookup, unspecified_value)             \
bool function(uint64_t value, uint64_t *address, uint64_t *unspecified)      \
{                                                                          \
    *address = (uintptr_t)lookup(value);                                    \
    *unspecified = value == unspecified_value;                              \
    return true;                                                           \
}

FF_VIVE_COLOR_NAME(ff_vive_record_range_name, av_color_range_name, AVCOL_RANGE_UNSPECIFIED)
FF_VIVE_COLOR_NAME(ff_vive_record_space_name, av_color_space_name, AVCOL_SPC_UNSPECIFIED)
FF_VIVE_COLOR_NAME(ff_vive_record_primaries_name, av_color_primaries_name, AVCOL_PRI_UNSPECIFIED)
FF_VIVE_COLOR_NAME(ff_vive_record_transfer_name, av_color_transfer_name, AVCOL_TRC_UNSPECIFIED)
FF_VIVE_COLOR_NAME(ff_vive_record_chroma_name, av_chroma_location_name, AVCHROMA_LOC_UNSPECIFIED)
FF_VIVE_COLOR_NAME(ff_vive_record_alpha_name, av_alpha_mode_name, AVALPHA_MODE_UNSPECIFIED)
#undef FF_VIVE_COLOR_NAME

bool ff_vive_record_frame_tags(uint64_t out, uint64_t frame)
{
    const AVFrame *f = (const AVFrame *)(uintptr_t)frame;
    show_tags(ff_vive_field_context(out), f->metadata, SECTION_ID_FRAME_TAGS);
    return true;
}

bool ff_vive_record_frame_log(uint64_t out, uint64_t level)
{
    show_log(ff_vive_field_context(out), SECTION_ID_FRAME_LOGS, SECTION_ID_FRAME_LOG, level);
    return true;
}

bool ff_vive_record_frame_sides(uint64_t out, uint64_t frame, uint64_t stream)
{
    print_frame_side_data(ff_vive_field_context(out), (const AVFrame *)(uintptr_t)frame, (const AVStream *)(uintptr_t)stream);
    return true;
}
#endif
