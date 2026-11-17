/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_metadata.h"
#include "av1_picture_formats.h"

typedef struct {
    AVCodecParserContext *parser;
    AVCodecContext *codec;
    AV1ParseContext *state;
    const uint8_t *data;
    int size;
} ViveAV1ParserCall;

static inline ViveAV1ParserCall *av1p_call(uint64_t job)
{
    return (ViveAV1ParserCall *)(uintptr_t)job;
}

static inline const CodedBitstreamAV1Context *av1p_syntax(const ViveAV1ParserCall *j)
{
    return j->state->cbc->priv_data;
}

bool ff_vive_av1p_extra(uint64_t job, uint64_t *failed)
{
    ViveAV1ParserCall *j = av1p_call(job);
    j->state->parsed_extradata = 1;
    *failed = ff_cbs_read_extradata_from_codec(j->state->cbc, &j->state->temporal_unit, j->codec) < 0;
    return true;
}

bool ff_vive_av1p_reset(uint64_t job)
{
    ff_cbs_fragment_reset(&av1p_call(job)->state->temporal_unit);
    return true;
}

bool ff_vive_av1p_read(uint64_t job, uint64_t *failed, uint64_t *count, uint64_t *sequence)
{
    ViveAV1ParserCall *j = av1p_call(job);
    CodedBitstreamFragment *td = &j->state->temporal_unit;
    *failed = ff_cbs_read(j->state->cbc, td, NULL, j->data, j->size) < 0;
    *count = td->nb_units;
    *sequence = !!av1p_syntax(j)->sequence_header;
    return true;
}

bool ff_vive_av1p_log(uint64_t job, uint64_t reason)
{
    static const char *const messages[] = {"Failed to parse extradata.", "Failed to parse temporal unit.",
                                           "No sequence header available"};
    av_log(av1p_call(job)->codec, reason ? AV_LOG_ERROR : AV_LOG_WARNING, "%s\n", messages[reason]);
    return true;
}

bool ff_vive_av1p_unit(uint64_t job, uint64_t i, uint64_t *type)
{
    *type = av1p_call(job)->state->temporal_unit.units[i].type;
    return true;
}

bool ff_vive_av1p_frame(uint64_t job, uint64_t i, uint64_t type, uint64_t *layer, uint64_t *show,
                        uint64_t *existing, uint64_t *kind, uint64_t *w, uint64_t *h,
                        uint64_t *rw, uint64_t *rh)
{
    const AV1RawOBU *obu = av1p_call(job)->state->temporal_unit.units[i].content;
    const AV1RawFrameHeader *f = type == AV1_OBU_FRAME ? &obu->obu.frame.header : &obu->obu.frame_header;
    *layer = obu->header.spatial_id;
    *show = f->show_frame;
    *existing = f->show_existing_frame;
    *kind = f->frame_type;
    *w = f->frame_width_minus_1;
    *h = f->frame_height_minus_1;
    *rw = f->render_width_minus_1;
    *rh = f->render_height_minus_1;
    return true;
}

bool ff_vive_av1p_publish(uint64_t job, uint64_t width, uint64_t height, uint64_t key,
                          uint64_t picture, uint64_t num, uint64_t den)
{
    static const enum AVPictureType pictures[] = {
        AV_PICTURE_TYPE_NONE, AV_PICTURE_TYPE_I, AV_PICTURE_TYPE_P, AV_PICTURE_TYPE_SP
    };
    ViveAV1ParserCall *j = av1p_call(job);
    j->parser->width = width;
    j->parser->height = height;
    j->parser->key_frame = key;
    if (picture) j->parser->pict_type = pictures[picture];
    j->parser->picture_structure = AV_PICTURE_STRUCTURE_FRAME;
    j->codec->sample_aspect_ratio = (AVRational){num, den};
    return true;
}

bool ff_vive_av1p_color(uint64_t job, uint64_t *depth, uint64_t *high, uint64_t *twelve,
                        uint64_t *mono, uint64_t *x, uint64_t *y, uint64_t *matrix,
                        uint64_t *primaries, uint64_t *transfer)
{
    const CodedBitstreamAV1Context *av1 = av1p_syntax(av1p_call(job));
    const AV1RawColorConfig *c = &av1->sequence_header->color_config;
    *depth = av1->bit_depth;
    *high = c->high_bitdepth;
    *twelve = c->twelve_bit;
    *mono = c->mono_chrome;
    *x = c->subsampling_x;
    *y = c->subsampling_y;
    *matrix = c->matrix_coefficients;
    *primaries = c->color_primaries;
    *transfer = c->transfer_characteristics;
    return true;
}

bool ff_vive_av1p_sequence(uint64_t job, uint64_t pixel, uint64_t *timing)
{
    ViveAV1ParserCall *j = av1p_call(job);
    const AV1RawSequenceHeader *seq = av1p_syntax(j)->sequence_header;
    const AV1RawColorConfig *c = &seq->color_config;
    if (pixel < FF_ARRAY_ELEMS(av1_surface_formats)) j->parser->format = av1_surface_formats[pixel];
    av_assert2(j->parser->format != AV_PIX_FMT_NONE);
    j->codec->profile = seq->seq_profile;
    j->codec->level = seq->seq_level_idx[0];
    j->codec->colorspace = c->matrix_coefficients;
    j->codec->color_primaries = c->color_primaries;
    j->codec->color_trc = c->transfer_characteristics;
    j->codec->color_range = c->color_range ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    *timing = seq->timing_info_present_flag;
    return true;
}

bool ff_vive_av1p_timing(uint64_t job, uint64_t *ticks, uint64_t *units, uint64_t *scale)
{
    const AV1RawSequenceHeader *seq = av1p_syntax(av1p_call(job))->sequence_header;
    *ticks = 1ULL + seq->timing_info.num_ticks_per_picture_minus_1;
    *units = seq->timing_info.num_units_in_display_tick;
    *scale = seq->timing_info.time_scale;
    return true;
}

bool ff_vive_av1p_rate(uint64_t job, uint64_t num, uint64_t den)
{
    av1p_call(job)->codec->framerate = (AVRational){num, den};
    return true;
}

static int av1_parser_parse(AVCodecParserContext *parser, AVCodecContext *codec, const uint8_t **out,
                            int *out_size, const uint8_t *data, int size)
{
    ViveAV1ParserCall j = {parser, codec, parser->priv_data, data, size};
    *out = data;
    *out_size = size;
    parser->key_frame = -1;
    parser->pict_type = AV_PICTURE_TYPE_NONE;
    parser->picture_structure = AV_PICTURE_STRUCTURE_UNKNOWN;
    j.state->cbc->log_ctx = codec;
    vive_av1_parser_read((uintptr_t)&j, codec->extradata_size, j.state->parsed_extradata);
    ff_cbs_fragment_reset(&j.state->temporal_unit);
    j.state->cbc->log_ctx = NULL;
    return size;
}
