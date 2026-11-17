/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg Vorbis I decoder, Denes Balatoni. */
#include "vorbis_dec_setup_abi.h"

static int vorbis_floor0_decode(vorbis_context *, vorbis_floor_data *, float *);
static int vorbis_floor1_decode(vorbis_context *, vorbis_floor_data *, float *);

static inline vorbis_context *vds_context(uint64_t handle)
{
    return (vorbis_context *)(uintptr_t)handle;
}

bool ff_vds_bits(uint64_t ctx, uint64_t width, uint64_t *value)
{
    *value = get_bits_long(&vds_context(ctx)->gb, width);
    return true;
}

#include "vds_books.h"
#include "vds_floors.h"

#define VDS_INVALID ((uint64_t)(int64_t)AVERROR_INVALIDDATA)
#define VDS_NOMEM ((uint64_t)(int64_t)AVERROR(ENOMEM))

bool ff_vds_new_residues(uint64_t ctx, uint64_t count, uint64_t *ok)
{
    vorbis_context *v = vds_context(ctx);
    v->residue_count = count;
    v->residues = av_calloc(count, sizeof(*v->residues));
    *ok = !!v->residues;
    return true;
}

bool ff_vds_residue(uint64_t ctx, uint64_t i, uint64_t kind, uint64_t begin,
                    uint64_t end, uint64_t size)
{
    vorbis_residue *r = &vds_context(ctx)->residues[i];
    r->type = kind;
    r->begin = begin;
    r->end = end;
    r->partition_size = size;
    return true;
}

bool ff_vds_residue_classes(uint64_t ctx, uint64_t i, uint64_t classes,
                            uint64_t book, uint64_t partitions, uint64_t *ok)
{
    vorbis_context *v = vds_context(ctx);
    vorbis_residue *r = &v->residues[i];
    r->classifications = classes;
    r->classbook = book;
    r->ptns_to_read = partitions;
    r->classifs = av_malloc_array(partitions, v->audio_channels);
    *ok = !!r->classifs;
    return true;
}

bool ff_vds_residue_book(uint64_t ctx, uint64_t i, uint64_t cls, uint64_t pass, uint64_t book)
{
    vds_context(ctx)->residues[i].books[cls][pass] = (int16_t)book;
    return true;
}

bool ff_vds_residue_pass(uint64_t ctx, uint64_t i, uint64_t pass)
{
    vds_context(ctx)->residues[i].maxpass = pass;
    return true;
}

bool ff_vds_new_mappings(uint64_t ctx, uint64_t count, uint64_t *ok)
{
    vorbis_context *v = vds_context(ctx);
    v->mapping_count = count;
    v->mappings = av_calloc(count, sizeof(*v->mappings));
    *ok = !!v->mappings;
    return true;
}

bool ff_vds_submap_count(uint64_t ctx, uint64_t i, uint64_t count)
{
    vds_context(ctx)->mappings[i].submaps = count;
    return true;
}

bool ff_vds_coupling_create(uint64_t ctx, uint64_t i, uint64_t steps, uint64_t *ok)
{
    vorbis_mapping *m = &vds_context(ctx)->mappings[i];
    m->coupling_steps = steps;
    m->magnitude = av_mallocz(steps);
    m->angle = av_mallocz(steps);
    *ok = m->magnitude && m->angle;
    return true;
}

bool ff_vds_coupling_pair(uint64_t ctx, uint64_t i, uint64_t j, uint64_t magnitude, uint64_t angle)
{
    vorbis_mapping *m = &vds_context(ctx)->mappings[i];
    m->magnitude[j] = magnitude;
    m->angle[j] = angle;
    return true;
}

bool ff_vds_mux_create(uint64_t ctx, uint64_t i, uint64_t channels, uint64_t *ok)
{
    vorbis_mapping *m = &vds_context(ctx)->mappings[i];
    m->mux = av_mallocz(channels);
    *ok = !!m->mux;
    return true;
}

bool ff_vds_mux_channel(uint64_t ctx, uint64_t i, uint64_t channel, uint64_t submap)
{
    vds_context(ctx)->mappings[i].mux[channel] = submap;
    return true;
}

bool ff_vds_submap(uint64_t ctx, uint64_t i, uint64_t j, uint64_t floor, uint64_t residue)
{
    vorbis_mapping *m = &vds_context(ctx)->mappings[i];
    m->submap_floor[j] = floor;
    m->submap_residue[j] = residue;
    return true;
}

bool ff_vds_new_modes(uint64_t ctx, uint64_t count, uint64_t *ok)
{
    vorbis_context *v = vds_context(ctx);
    v->mode_count = count;
    v->modes = av_calloc(count, sizeof(*v->modes));
    *ok = !!v->modes;
    return true;
}

bool ff_vds_mode(uint64_t ctx, uint64_t i, uint64_t block, uint64_t window, uint64_t transform, uint64_t mapping)
{
    vorbis_mode *m = &vds_context(ctx)->modes[i];
    m->blockflag = block;
    m->windowtype = window;
    m->transformtype = transform;
    m->mapping = mapping;
    return true;
}

bool ff_vds_parse_codebooks(uint64_t ctx, uint64_t *result)
{
    *result = (int64_t)vds_parse_codebooks(vds_context(ctx));
    return true;
}

bool ff_vds_parse_time(uint64_t ctx, uint64_t *result)
{
    return vive_vds_time_domains(ctx, VDS_INVALID, result);
}

bool ff_vds_parse_floors(uint64_t ctx, uint64_t *result)
{
    *result = (int64_t)vds_parse_floors(vds_context(ctx));
    return true;
}

bool ff_vds_parse_residues(uint64_t ctx, uint64_t *result)
{
    uint8_t cascade[64];
    return vive_vds_residues(ctx, cascade, sizeof(cascade), vds_context(ctx)->codebook_count,
                             VDS_INVALID, VDS_NOMEM, result);
}

bool ff_vds_parse_mappings(uint64_t ctx, uint64_t *result)
{
    vorbis_context *v = vds_context(ctx);
    return vive_vds_mappings(ctx, v->audio_channels, v->floor_count, v->residue_count,
                             VDS_INVALID, VDS_NOMEM, result);
}

bool ff_vds_parse_modes(uint64_t ctx, uint64_t *result)
{
    return vive_vds_modes(ctx, vds_context(ctx)->mapping_count, VDS_INVALID, VDS_NOMEM, result);
}

bool ff_vds_ident_base(uint64_t ctx, uint64_t version, uint64_t channels)
{
    vorbis_context *v = vds_context(ctx);
    v->version = version;
    v->audio_channels = channels;
    return true;
}

bool ff_vds_samplerate(uint64_t ctx, uint64_t rate)
{
    vds_context(ctx)->audio_samplerate = rate;
    return true;
}

bool ff_vds_bitrates(uint64_t ctx, uint64_t maximum, uint64_t nominal, uint64_t minimum)
{
    vorbis_context *v = vds_context(ctx);
    v->bitrate_maximum = maximum;
    v->bitrate_nominal = nominal;
    v->bitrate_minimum = minimum;
    return true;
}

bool ff_vds_window(uint64_t ctx, uint64_t i, uint64_t size, uint64_t table)
{
    vorbis_context *v = vds_context(ctx);
    v->blocksize[i] = size;
    v->win[i] = ff_vorbis_vwin[table];
    return true;
}

bool ff_vds_frame_buffers(uint64_t ctx, uint64_t samples, uint64_t overlap, uint64_t channels, uint64_t *ok)
{
    vorbis_context *v = vds_context(ctx);
    v->channel_residues = av_malloc_array(samples, channels * sizeof(*v->channel_residues));
    v->saved = av_calloc(overlap, channels * sizeof(*v->saved));
    *ok = v->channel_residues && v->saved;
    return true;
}

bool ff_vds_previous(uint64_t ctx, uint64_t window)
{
    vds_context(ctx)->previous_window = (int8_t)window;
    return true;
}

bool ff_vds_transform(uint64_t ctx, uint64_t i, uint64_t length, uint64_t *result)
{
    vorbis_context *v = vds_context(ctx);
    float scale = -1.0f;
    *result = (int64_t)av_tx_init(&v->mdct[i], &v->mdct_fn[i], AV_TX_FLOAT_MDCT, 1, length, &scale, 0);
    return true;
}

bool ff_vds_float_dsp(uint64_t ctx, uint64_t *ok)
{
    vorbis_context *v = vds_context(ctx);
    v->fdsp = avpriv_float_dsp_alloc(v->avctx->flags & AV_CODEC_FLAG_BITEXACT);
    *ok = !!v->fdsp;
    return true;
}

typedef struct VdsExtradata {
    AVCodecContext *avctx;
    const uint8_t *start[3];
    int size[3];
} VdsExtradata;

bool ff_vds_begin_open(uint64_t job)
{
    AVCodecContext *avctx = ((VdsExtradata *)(uintptr_t)job)->avctx;
    vorbis_context *v = avctx->priv_data;
    v->avctx = avctx;
    ff_vorbisdsp_init(&v->dsp);
    avctx->sample_fmt = AV_SAMPLE_FMT_FLTP;
    return true;
}

bool ff_vds_split_headers(uint64_t job, uint64_t *result)
{
    VdsExtradata *j = (void *)(uintptr_t)job;
    *result = (int64_t)avpriv_split_xiph_headers(j->avctx->extradata, j->avctx->extradata_size,
                                                 30, j->start, j->size);
    return true;
}

bool ff_vds_open_header(uint64_t job, uint64_t i)
{
    VdsExtradata *j = (void *)(uintptr_t)job;
    vorbis_context *v = j->avctx->priv_data;
    init_get_bits(&v->gb, j->start[i], j->size[i]*8);
    return true;
}

bool ff_vds_layout(uint64_t ctx)
{
    vorbis_context *v = vds_context(ctx);
    AVCodecContext *avctx = v->avctx;
    av_channel_layout_uninit(&avctx->ch_layout);
    if (v->audio_channels > 8) {
        avctx->ch_layout.order = AV_CHANNEL_ORDER_UNSPEC;
        avctx->ch_layout.nb_channels = v->audio_channels;
    } else {
        av_channel_layout_copy(&avctx->ch_layout, &ff_vorbis_ch_layouts[v->audio_channels-1]);
    }
    avctx->sample_rate = v->audio_samplerate;
    return true;
}

bool ff_vds_active_counts(uint64_t ctx, uint64_t *residues, uint64_t *books,
                          uint64_t *floors, uint64_t *maps)
{
    vorbis_context *v = vds_context(ctx);
    *residues = v->residues ? v->residue_count : 0;
    *books = v->codebooks ? v->codebook_count : 0;
    *floors = v->floors ? v->floor_count : 0;
    *maps = v->mappings ? v->mapping_count : 0;
    return true;
}

bool ff_vds_drop_audio(uint64_t ctx)
{
    vorbis_context *v = vds_context(ctx);
    av_freep(&v->channel_residues);
    av_freep(&v->saved);
    av_freep(&v->fdsp);
    return true;
}

bool ff_vds_drop_residue(uint64_t ctx, uint64_t i)
{
    av_freep(&vds_context(ctx)->residues[i].classifs);
    return true;
}

bool ff_vds_drop_residues_modes(uint64_t ctx)
{
    vorbis_context *v = vds_context(ctx);
    av_freep(&v->residues);
    av_freep(&v->modes);
    return true;
}

bool ff_vds_drop_transform(uint64_t ctx, uint64_t i)
{
    av_tx_uninit(&vds_context(ctx)->mdct[i]);
    return true;
}

bool ff_vds_drop_codebook(uint64_t ctx, uint64_t i)
{
    vorbis_codebook *b = &vds_context(ctx)->codebooks[i];
    av_freep(&b->codevectors);
    ff_vlc_free(&b->vlc);
    return true;
}

bool ff_vds_drop_codebooks(uint64_t ctx)
{
    av_freep(&vds_context(ctx)->codebooks);
    return true;
}

bool ff_vds_floor_kind(uint64_t ctx, uint64_t i, uint64_t *kind)
{
    *kind = vds_context(ctx)->floors[i].floor_type;
    return true;
}

bool ff_vds_drop_floor_zero(uint64_t ctx, uint64_t i)
{
    vorbis_floor0 *f = &vds_context(ctx)->floors[i].data.t0;
    av_freep(&f->map[0]);
    av_freep(&f->map[1]);
    av_freep(&f->book_list);
    av_freep(&f->lsp);
    return true;
}

bool ff_vds_drop_floor_one(uint64_t ctx, uint64_t i)
{
    av_freep(&vds_context(ctx)->floors[i].data.t1.list);
    return true;
}

bool ff_vds_drop_floors(uint64_t ctx)
{
    av_freep(&vds_context(ctx)->floors);
    return true;
}

bool ff_vds_drop_mapping(uint64_t ctx, uint64_t i)
{
    vorbis_mapping *m = &vds_context(ctx)->mappings[i];
    av_freep(&m->angle);
    av_freep(&m->magnitude);
    av_freep(&m->mux);
    return true;
}

bool ff_vds_drop_mappings(uint64_t ctx)
{
    av_freep(&vds_context(ctx)->mappings);
    return true;
}

bool ff_vds_zero_saved(uint64_t ctx, uint64_t count)
{
    vorbis_context *v = vds_context(ctx);
    memset(v->saved, 0, count * sizeof(*v->saved));
    return true;
}

bool ff_vds_reset_packet(uint64_t ctx)
{
    vds_context(ctx)->first_frame = 0;
    return true;
}

bool ff_vds_diagnostic(uint64_t ctx, uint64_t id)
{
    static const char *const messages[] = {
        "Vorbis id header packet corrupt (no vorbis signature).", "Invalid number of channels",
        "Invalid samplerate", "Vorbis id header packet corrupt (illegal blocksize).",
        "Vorbis id header packet corrupt (framing flag not set).",
        "Vorbis setup header packet corrupt (no vorbis signature).",
        "Vorbis setup header packet corrupt (codebooks).", "Vorbis setup header packet corrupt (time domain transforms).",
        "Vorbis setup header packet corrupt (floors).", "Vorbis setup header packet corrupt (residues).",
        "Vorbis setup header packet corrupt (mappings).", "Vorbis setup header packet corrupt (modes).",
        "Vorbis setup header packet corrupt (framing flag).", "Extradata missing.", "Extradata corrupt.",
        "First header is not the id header.", "Id header corrupt.", "Third header is not the setup header.",
        "Setup header corrupt."
    };
    av_log(vds_context(ctx)->avctx, AV_LOG_ERROR, "%s\n", messages[id]);
    return true;
}

static int vorbis_parse_id_hdr(vorbis_context *v)
{
    uint64_t result;
    return vive_vds_ident((uintptr_t)v, VDS_INVALID, VDS_NOMEM, &result) ? (int)result : AVERROR_INVALIDDATA;
}

static int vorbis_parse_setup_hdr(vorbis_context *v)
{
    uint64_t result;
    return vive_vds_setup((uintptr_t)v, VDS_INVALID, &result) ? (int)result : AVERROR_INVALIDDATA;
}

static void vorbis_free(vorbis_context *v)
{
    av_assert0(vive_vds_free((uintptr_t)v));
}

static av_cold int vorbis_decode_init(AVCodecContext *avctx)
{
    VdsExtradata job = { .avctx = avctx };
    uint64_t result;
    return vive_vds_open((uintptr_t)&job, (uintptr_t)avctx->priv_data, avctx->extradata_size,
                         VDS_INVALID, VDS_NOMEM, &result) ? (int)result : AVERROR_INVALIDDATA;
}

static av_cold int vorbis_decode_close(AVCodecContext *avctx)
{
    vorbis_free(avctx->priv_data);
    return 0;
}

static av_cold void vorbis_decode_flush(AVCodecContext *avctx)
{
    vorbis_context *v = avctx->priv_data;
    av_assert0(vive_vds_flush((uintptr_t)v, !!v->saved, v->blocksize[1], v->audio_channels));
}
