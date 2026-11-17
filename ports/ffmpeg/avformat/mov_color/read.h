/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_mov_color.h>

typedef struct FFColrRead {
    MOVContext *mov;
    AVIOContext *io;
    AVStream *st;
    HEIFItem *item;
    uint8_t type[5];
} FFColrRead;
static FFColrRead *colr_read(uint64_t raw) { return (FFColrRead *)(uintptr_t)raw; }

bool ff_vive_colr_type(uint64_t raw, uint64_t *status, uint64_t *tag)
{
    FFColrRead *c = colr_read(raw);
    *status = (int64_t)ffio_read_size(c->io, c->type, 4);
    *tag = AV_RB32(c->type);
    return true;
}
bool ff_vive_colr_word(uint64_t raw, uint64_t width, uint64_t *value)
{
    AVIOContext *io = colr_read(raw)->io;
    *value = width == 16 ? avio_rb16(io) : avio_r8(io);
    return true;
}
bool ff_vive_colr_unknown(uint64_t raw)
{
    FFColrRead *c = colr_read(raw);
    av_log(c->mov->fc, AV_LOG_WARNING, "unsupported color_parameter_type %s\n", c->type);
    return true;
}
bool ff_vive_colr_stream_profile(uint64_t raw, uint64_t size, uint64_t *address)
{
    AVCodecParameters *par = colr_read(raw)->st->codecpar;
    AVPacketSideData *sd = av_packet_side_data_new(&par->coded_side_data, &par->nb_coded_side_data,
                                                   AV_PKT_DATA_ICC_PROFILE, size, 0);
    *address = sd ? (uintptr_t)sd->data : 0;
    return !!sd;
}
bool ff_vive_colr_free_profile(uint64_t raw)
{
    av_freep(&colr_read(raw)->item->icc_profile);
    return true;
}
bool ff_vive_colr_item_profile(uint64_t raw, uint64_t size, uint64_t *address)
{
    *address = (uintptr_t)(colr_read(raw)->item->icc_profile = av_malloc(size));
    return !!*address;
}
bool ff_vive_colr_item_size(uint64_t raw, uint64_t size)
{
    colr_read(raw)->item->icc_profile_size = size;
    return true;
}
bool ff_vive_colr_read_profile(uint64_t raw, uint64_t address, uint64_t size, uint64_t *status)
{
    *status = (int64_t)ffio_read_size(colr_read(raw)->io, (uint8_t *)(uintptr_t)address, (int)size);
    return true;
}
bool ff_vive_colr_trace(uint64_t raw, uint64_t event, uint64_t pri, uint64_t trc, uint64_t matrix)
{
    FFColrRead *c = colr_read(raw);
    if (!event)
        av_log(c->mov->fc, AV_LOG_TRACE, "%s: pri %d trc %d matrix %d", c->type, (int)pri, (int)trc, (int)matrix);
    else if (event == 1)
        av_log(c->mov->fc, AV_LOG_TRACE, " full %"PRIu8, (uint8_t)pri);
    else
        av_log(c->mov->fc, AV_LOG_TRACE, "\n");
    return true;
}
bool ff_vive_colr_range(uint64_t raw, uint64_t value)
{
    colr_read(raw)->st->codecpar->color_range = value;
    return true;
}
bool ff_vive_colr_has_name(uint64_t table, uint64_t value, uint64_t *found)
{
    const char *name = table == 0 ? av_color_primaries_name(value) :
                       table == 1 ? av_color_transfer_name(value) : av_color_space_name(value);
    *found = !!name;
    return true;
}
bool ff_vive_colr_set(uint64_t raw, uint64_t pri, uint64_t trc, uint64_t matrix)
{
    AVCodecParameters *par = colr_read(raw)->st->codecpar;
    par->color_primaries = pri;
    par->color_trc = trc;
    par->color_space = matrix;
    return true;
}
static int mov_read_colr(MOVContext *c, AVIOContext *pb, MOVAtom atom)
{
    FFColrRead job = { .mov = c, .io = pb, .st = get_curr_st(c) };
    if (!job.st)
        job.item = get_heif_item(c, c->cur_item_id);
    uint64_t status;
    vive_mov_color_read((uintptr_t)&job, job.st ? 1 : job.item ? 2 : 0, atom.size,
                        (uint64_t)(int64_t)AVERROR(ENOMEM), &status);
    return (int64_t)status;
}
