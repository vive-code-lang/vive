/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Native Vorbis encoder by Oded Shimon. This adapter owns FFmpeg's typed
 * allocation, transform and frame-queue APIs for the checked preset. */
#include "vorbisenc_checked.h"
#include "libavutil/intfloat.h"

typedef struct VESConfiguration {
    vorbis_enc_codebook books[29];
    vorbis_enc_floor floor;
    vorbis_enc_floor_class classes[5];
    int floor_books[5][4];
    int partitions[NUM_FLOOR_PARTITIONS];
    vorbis_floor1_entry posts[29];
    vorbis_enc_residue residue;
    int8_t residue_books[10][8];
    float maxes[10][2];
    vorbis_enc_mapping mapping;
    int mux[2], submap_floor, submap_residue, mag, ang;
    vorbis_enc_mode modes[2];
} VESConfiguration;

static AVCodecContext *ves_av(uint64_t job)
{
    return (AVCodecContext *)(uintptr_t)job;
}

static vorbis_enc_context *ves_context(uint64_t job)
{
    return ves_av(job)->priv_data;
}

/* books is the first member, and the native encoder retains its address. */
static VESConfiguration *ves_config(vorbis_enc_context *venc)
{
    return (VESConfiguration *)venc->codebooks;
}

bool ff_ves_allocate(uint64_t job, uint64_t channels, uint64_t rate, uint64_t block, uint64_t *ok)
{
    vorbis_enc_context *venc = ves_context(job);
    VESConfiguration *cfg = av_mallocz(sizeof(*cfg));
    *ok = cfg != NULL;
    if (!cfg)
        return true;
    venc->channels = channels;
    venc->sample_rate = rate;
    venc->log2_blocksize[0] = venc->log2_blocksize[1] = block;
    venc->ncodebooks = FF_ARRAY_ELEMS(cfg->books);
    venc->codebooks = cfg->books;
    venc->nfloors = venc->nresidues = venc->nmappings = 1;
    venc->floors = &cfg->floor;
    venc->residues = &cfg->residue;
    venc->mappings = &cfg->mapping;
    venc->nmodes = FF_ARRAY_ELEMS(cfg->modes);
    venc->modes = cfg->modes;
    return true;
}

bool ff_ves_init_book(uint64_t job, uint64_t index, uint64_t dim, uint64_t stored,
                      uint64_t entries, uint64_t minimum, uint64_t delta, uint64_t radix,
                      uint64_t lat, uint64_t qat, uint64_t *ok)
{
    vorbis_enc_codebook *b = &ves_context(job)->codebooks[index];
    b->ndimensions = dim;
    b->nentries = entries;
    b->min = -(int)minimum;
    b->delta = delta;
    b->lookup = !!radix;
    b->lens = av_malloc_array(entries, sizeof(*b->lens));
    b->codewords = av_malloc_array(entries, sizeof(*b->codewords));
    *ok = b->lens && b->codewords;
    if (!*ok)
        return true;
    if (!vive_ves_lengths(codebooks + lat, stored, b->lens, entries))
        return false;
    if (ff_vorbis_len2vlc(b->lens, b->codewords, entries) < 0)
        return false;
    if (!radix)
        return true;
    b->quantlist = av_malloc_array(radix, sizeof(*b->quantlist));
    b->dimensions = av_malloc_array(entries * dim, sizeof(*b->dimensions));
    b->pow2 = av_malloc_array(entries, sizeof(*b->pow2));
    *ok = b->quantlist && b->dimensions && b->pow2;
    if (!*ok)
        return true;
    return vive_ves_vectors(quant_tables + qat, radix,
                            (uint8_t *)b->quantlist, radix * sizeof(*b->quantlist),
                            (uint8_t *)b->dimensions, entries * dim * sizeof(*b->dimensions),
                            (uint8_t *)b->pow2, entries * sizeof(*b->pow2),
                            dim, entries, minimum, delta, HAVE_BIGENDIAN);
}

bool ff_ves_floor(uint64_t job, uint64_t partitions, uint64_t nclasses, uint64_t multiplier,
                  uint64_t bits, uint64_t nposts)
{
    VESConfiguration *c = ves_config(ves_context(job));
    c->floor = (vorbis_enc_floor) {
        .partitions = partitions, .partition_to_class = c->partitions,
        .nclasses = nclasses, .classes = c->classes, .multiplier = multiplier,
        .rangebits = bits, .values = nposts, .list = c->posts,
    };
    return vive_ves_floor_rows((uint8_t *)c->partitions, sizeof(c->partitions),
                               (uint8_t *)c->posts, sizeof(c->posts), HAVE_BIGENDIAN);
}

bool ff_ves_class(uint64_t job, uint64_t index, uint64_t dim, uint64_t subclass, uint64_t master)
{
    VESConfiguration *cfg = ves_config(ves_context(job));
    cfg->classes[index] = (vorbis_enc_floor_class) {
        .dim = dim, .subclass = subclass, .masterbook = master, .books = cfg->floor_books[index],
    };
    return vive_ves_floor_books((uint8_t *)cfg->floor_books[index], sizeof(cfg->floor_books[index]),
                                index, 1U << subclass, HAVE_BIGENDIAN);
}

bool ff_ves_sort(uint64_t job, uint64_t *status)
{
    vorbis_enc_floor *fc = ves_context(job)->floors;
    *status = (int64_t)ff_vorbis_ready_floor1_list(ves_av(job), fc->list, fc->values);
    return true;
}

bool ff_ves_residue(uint64_t job, uint64_t type, uint64_t begin, uint64_t end,
                    uint64_t size, uint64_t count, uint64_t master)
{
    VESConfiguration *cfg = ves_config(ves_context(job));
    cfg->residue = (vorbis_enc_residue) {
        .type = type, .begin = begin, .end = end, .partition_size = size,
        .classifications = count, .classbook = master,
        .books = cfg->residue_books, .maxes = cfg->maxes,
    };
    return vive_ves_residue_books((uint8_t *)cfg->residue_books, sizeof(cfg->residue_books));
}

bool ff_ves_limits(uint64_t job, uint64_t index, uint64_t book_plus_one)
{
    VESConfiguration *cfg = ves_config(ves_context(job));
    const vorbis_enc_codebook *b = book_plus_one ? &cfg->books[book_plus_one-1] : NULL;
    uint64_t l, r;
    if (!vive_ves_limits(b ? b->lens : NULL, b ? b->nentries : 0,
                         b ? (const uint8_t *)b->dimensions : NULL,
                         b ? b->nentries * b->ndimensions * sizeof(float) : 0,
                         b ? b->ndimensions : 0, HAVE_BIGENDIAN, &l, &r))
        return false;
    cfg->maxes[index][0] = av_int2float(l);
    cfg->maxes[index][1] = av_int2float(r);
    return true;
}

bool ff_ves_mapping(uint64_t job, uint64_t submaps, uint64_t steps, uint64_t magnitude, uint64_t angle)
{
    VESConfiguration *cfg = ves_config(ves_context(job));
    cfg->mapping = (vorbis_enc_mapping) {
        .submaps = submaps, .mux = cfg->mux, .floor = &cfg->submap_floor,
        .residue = &cfg->submap_residue, .coupling_steps = steps,
        .magnitude = &cfg->mag, .angle = &cfg->ang,
    };
    cfg->mag = magnitude;
    cfg->ang = angle;
    return true;
}

bool ff_ves_mode(uint64_t job, uint64_t index, uint64_t block, uint64_t mapping)
{
    ves_context(job)->modes[index] = (vorbis_enc_mode){ .blockflag = block, .mapping = mapping };
    return true;
}

bool ff_ves_workspace(uint64_t job, uint64_t span, uint64_t channels, uint64_t *ok)
{
    vorbis_enc_context *venc = ves_context(job);
    size_t count = span * channels;
    venc->saved   = av_malloc_array(count/2, sizeof(float));
    venc->samples = av_malloc_array(count, sizeof(float));
    venc->floor   = av_malloc_array(count/2, sizeof(float));
    venc->coeffs  = av_malloc_array(count/2, sizeof(float));
    venc->scratch = av_malloc_array(count, sizeof(float));
    *ok = venc->saved && venc->samples && venc->floor && venc->coeffs && venc->scratch;
    return true;
}

bool ff_ves_dsp(uint64_t job, uint64_t *ok)
{
    vorbis_enc_context *venc = ves_context(job);
    venc->fdsp = avpriv_float_dsp_alloc(ves_av(job)->flags & AV_CODEC_FLAG_BITEXACT);
    *ok = venc->fdsp != NULL;
    return true;
}

bool ff_ves_transform(uint64_t job, uint64_t slot, uint64_t window, uint64_t n, uint64_t *status)
{
    vorbis_enc_context *venc = ves_context(job);
    float scale = 1.0f;
    venc->win[slot] = ff_vorbis_vwin[window];
    *status = (int64_t)av_tx_init(&venc->mdct[slot], &venc->mdct_fn[slot], AV_TX_FLOAT_MDCT, 0, n, &scale, 0);
    return true;
}

bool ff_ves_headers(uint64_t job, uint64_t rate, uint64_t *ok)
{
    AVCodecContext *av = ves_av(job);
    vorbis_enc_context *venc = av->priv_data;
    uint8_t *tmp = (uint8_t *)venc->scratch;
    size_t capacity = ((size_t)1 << venc->log2_blocksize[1]) * venc->channels * sizeof(float);
    uint64_t n;
    if (!vive_ves_headers(tmp, capacity, codebooks, sizeof(codebooks), quant_tables,
                          sizeof(quant_tables), rate, &n))
        return false;
    av->extradata = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
    *ok = av->extradata != NULL;
    if (*ok) {
        memcpy(av->extradata, tmp, n);
        av->extradata_size = n;
    }
    return true;
}

bool ff_ves_start(uint64_t job, uint64_t quality, uint64_t frame, uint64_t padding)
{
    AVCodecContext *av = ves_av(job);
    vorbis_enc_context *venc = av->priv_data;
    venc->quality = av_int2float(quality);
    av->bit_rate = 0;
    av->frame_size = frame;
    av->initial_padding = padding;
    ff_af_queue_init(av, &venc->afq);
    return true;
}

bool ff_ves_count_books(uint64_t job, uint64_t *count)
{
    vorbis_enc_context *venc = ves_context(job);
    *count = venc->codebooks ? venc->ncodebooks : 0;
    return true;
}

bool ff_ves_release_book(uint64_t job, uint64_t index)
{
    vorbis_enc_codebook *b = &ves_context(job)->codebooks[index];
    av_freep(&b->lens);
    av_freep(&b->codewords);
    av_freep(&b->quantlist);
    av_freep(&b->dimensions);
    av_freep(&b->pow2);
    return true;
}

bool ff_ves_release(uint64_t job)
{
    vorbis_enc_context *venc = ves_context(job);
    av_freep(&venc->codebooks);
    venc->floors = NULL;
    venc->mappings = NULL;
    venc->residues = NULL;
    venc->modes = NULL;
    av_freep(&venc->saved);
    av_freep(&venc->samples);
    av_freep(&venc->floor);
    av_freep(&venc->coeffs);
    av_freep(&venc->scratch);
    av_freep(&venc->fdsp);
    return true;
}

bool ff_ves_uninit_transform(uint64_t job, uint64_t slot)
{
    av_tx_uninit(&ves_context(job)->mdct[slot]);
    return true;
}

bool ff_ves_close_queues(uint64_t job)
{
    vorbis_enc_context *venc = ves_context(job);
    ff_af_queue_close(&venc->afq);
    ff_bufqueue_discard_all(&venc->bufqueue);
    return true;
}

static av_cold int vorbis_encode_init(AVCodecContext *avctx)
{
    uint64_t status;
    if (!vive_ves_open((uintptr_t)avctx, avctx->ch_layout.nb_channels, avctx->sample_rate,
                       avctx->flags & AV_CODEC_FLAG_QSCALE, (int64_t)avctx->global_quality,
                       FF_QP2LAMBDA, (int64_t)AVERROR(ENOMEM), (int64_t)AVERROR_BUG, &status))
        return AVERROR_BUG;
    if ((int)status == -1)
        av_log(avctx, AV_LOG_ERROR, "Current FFmpeg Vorbis encoder only supports 2 channels.\n");
    return (int)status;
}

static av_cold int vorbis_encode_close(AVCodecContext *avctx)
{
    return vive_ves_close((uintptr_t)avctx) ? 0 : AVERROR_BUG;
}
