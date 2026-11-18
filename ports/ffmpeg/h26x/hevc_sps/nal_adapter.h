/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_sps.h>

typedef struct ViveSPSNAL {
    GetBitContext *gb;
    AVCodecContext *avctx;
    HEVCParamSets *sets;
    HEVCSPS *sps;
    unsigned layer;
    int apply;
} ViveSPSNAL;

static inline ViveSPSNAL *nal_job(uint64_t job) { return (ViveSPSNAL *)(uintptr_t)job; }

bool ff_vive_sets_allocate(uint64_t job, uint64_t *ok)
{
    ViveSPSNAL *j = nal_job(job);
    j->sps = av_refstruct_alloc_ext(sizeof(*j->sps), 0, NULL, hevc_sps_free);
    *ok = !!j->sps;
    return true;
}

bool ff_vive_sets_snapshot(uint64_t job, uint64_t *ok)
{
    ViveSPSNAL *j = nal_job(job);
    j->sps->data_size = get_bits_bytesize(j->gb, 1);
    j->sps->data = av_memdup(j->gb->buffer, j->sps->data_size);
    *ok = !!j->sps->data;
    return true;
}

bool ff_vive_sets_parse(uint64_t job, uint64_t *status, uint64_t *id)
{
    ViveSPSNAL *j = nal_job(job);
    unsigned slot = 0;
    *status = (int64_t)ff_hevc_parse_sps(j->sps, j->gb, &slot, j->layer, j->apply,
                                         j->sets->vps_list, j->avctx);
    *id = slot;
    return true;
}

bool ff_vive_sets_announce(uint64_t job)
{
    av_log(nal_job(job)->avctx, AV_LOG_DEBUG, "Decoding SPS\n");
    return true;
}

bool ff_vive_sets_parsed(uint64_t job, uint64_t id)
{
    ViveSPSNAL *j = nal_job(job);
    const HEVCSPS *s = j->sps;
    av_log(j->avctx, AV_LOG_DEBUG, "Parsed SPS: id %d; coded wxh: %dx%d; "
           "cropped wxh: %dx%d; pix_fmt: %s.\n", (int)id, s->width, s->height,
           s->width - (s->output_window.left_offset + s->output_window.right_offset),
           s->height - (s->output_window.top_offset + s->output_window.bottom_offset),
           av_get_pix_fmt_name(s->pix_fmt));
    return true;
}

bool ff_vive_sets_equal(uint64_t job, uint64_t id, uint64_t *same)
{
    ViveSPSNAL *j = nal_job(job);
    const HEVCSPS *old = j->sets->sps_list[id];
    return vive_hevc_sps_same_data(old->data, old->data_size, j->sps->data, j->sps->data_size, same);
}

bool ff_vive_sets_discard(uint64_t job)
{
    av_refstruct_unref(&nal_job(job)->sps);
    return true;
}

bool ff_vive_sets_install(uint64_t job, uint64_t id)
{
    ViveSPSNAL *j = nal_job(job);
    j->sets->sps_list[id] = j->sps;
    return true;
}

int ff_hevc_decode_nal_sps(GetBitContext *gb, AVCodecContext *avctx, HEVCParamSets *ps,
                           unsigned layer, int apply)
{
    ViveSPSNAL job = { .gb = gb, .avctx = avctx, .sets = ps, .layer = layer, .apply = apply };
    uint64_t result;
    if (!vive_hevc_decode_sequence((uintptr_t)&job, (uintptr_t)ps, (int64_t)AVERROR(ENOMEM),
                                   avctx->debug & FF_DEBUG_BITSTREAM, &result))
        return AVERROR_INVALIDDATA;
    return (int)result;
}
