/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <h26x_bit_context.h>
#include <vive_evc_slice.h>

typedef struct FFViveEvcSlice {
    const EVCParamSets *ps;
    EVCParserSliceHeader *out;
} FFViveEvcSlice;

static inline const EVCParserSPS *evcs_sps(const EVCParamSets *ps, const EVCParserPPS *pps)
{
    return pps ? ps->sps[pps->pps_seq_parameter_set_id] : NULL;
}

static inline FFViveEvcSlice *evcs(uint64_t job)
{
    return (FFViveEvcSlice *)(uintptr_t)job;
}

bool ff_vive_evcs_parameters(uint64_t job, uint64_t id, uint64_t *present, uint64_t *single,
                             uint64_t *arbitrary, uint64_t *tile_width, uint64_t *mmvd, uint64_t *alf,
                             uint64_t *chroma, uint64_t *explicit_poc, uint64_t *poc_width)
{
    const EVCParamSets *ps = evcs(job)->ps;
    const EVCParserPPS *p = id < FF_ARRAY_ELEMS(ps->pps) ? ps->pps[id] : NULL;
    const EVCParserSPS *s = evcs_sps(ps, p);
    *present = !!s;
    if (!s) {
        *single = *arbitrary = *tile_width = *mmvd = *alf = *chroma = *explicit_poc = *poc_width = 0;
        return true;
    }
    *single = p->single_tile_in_pic_flag;
    *arbitrary = p->arbitrary_slice_present_flag;
    *tile_width = p->tile_id_len_minus1 + 1;
    *mmvd = s->sps_mmvd_flag;
    *alf = s->sps_alf_flag;
    *chroma = s->chroma_format_idc;
    *explicit_poc = s->sps_pocs_flag;
    *poc_width = s->log2_max_pic_order_cnt_lsb_minus4 + 4;
    return true;
}

bool ff_vive_evcs_clear(uint64_t job, uint64_t id)
{
    EVCParserSliceHeader *h = evcs(job)->out;
    memset(h, 0, sizeof(*h));
    h->slice_pic_parameter_set_id = id;
    return true;
}

bool ff_vive_evcs_tiles(uint64_t job, uint64_t single, uint64_t first, uint64_t arbitrary,
                        uint64_t last, uint64_t remaining)
{
    EVCParserSliceHeader *h = evcs(job)->out;
    h->single_tile_in_slice_flag = single;
    h->first_tile_id = first;
    h->arbitrary_slice_flag = arbitrary;
    h->last_tile_id = last;
    h->num_remaining_tiles_in_slice_minus1 = remaining;
    return true;
}

bool ff_vive_evcs_picture(uint64_t job, uint64_t kind, uint64_t prior, uint64_t mmvd, uint64_t lsb)
{
    EVCParserSliceHeader *h = evcs(job)->out;
    h->slice_type = kind;
    h->no_output_of_prior_pics_flag = prior;
    h->mmvd_group_enable_flag = mmvd;
    h->slice_pic_order_cnt_lsb = lsb;
    return true;
}

bool ff_vive_evcs_alf(uint64_t job, uint64_t enabled, uint64_t luma, uint64_t map, uint64_t components,
                      uint64_t cb, uint64_t cb_map, uint64_t cr, uint64_t cr_map)
{
    EVCParserSliceHeader *h = evcs(job)->out;
    h->slice_alf_enabled_flag = enabled;
    h->slice_alf_luma_aps_id = luma;
    h->slice_alf_map_flag = map;
    h->slice_alf_chroma_idc = components;
    h->slice_alf_chroma_aps_id = cb;
    h->slice_alf_chroma_map_flag = cb_map;
    h->slice_alf_chroma2_aps_id = cr;
    h->slice_alf_chroma2_map_flag = cr_map;
    return true;
}

int ff_evc_parse_slice_header(GetBitContext *gb, EVCParserSliceHeader *sh,
                              const EVCParamSets *ps, enum EVCNALUnitType type)
{
    const FFViveH26xBits bits = ff_vive_h26x_bits(gb);
    FFViveEvcSlice job = { ps, sh };
    uint64_t next, invalid;
    if (!vive_evc_slice_header(bits.data, bits.bytes, (uint8_t *)sh->delta_tile_id_minus1,
                               sizeof(sh->delta_tile_id_minus1), bits.pos, bits.limit, (uintptr_t)&job,
                               type == EVC_IDR_NUT, HAVE_BIGENDIAN, &next, &invalid))
        return AVERROR_BUG;
    ff_vive_h26x_at(gb, next);
    return invalid ? AVERROR_INVALIDDATA : 0;
}

int ff_evc_derive_poc(const EVCParamSets *ps, const EVCParserSliceHeader *sh,
                      EVCParserPoc *poc, enum EVCNALUnitType type, int tid)
{
    const EVCParserSPS *sps = evcs_sps(ps, ps->pps[sh->slice_pic_parameter_set_id]);
    uint64_t picture, reference, doc, invalid;
    if (!sps)
        return AVERROR_INVALIDDATA;
    if (!vive_evc_slice_poc(sps->sps_pocs_flag, sps->log2_max_pic_order_cnt_lsb_minus4,
                            sps->log2_sub_gop_length, type == EVC_IDR_NUT, tid, sh->slice_pic_order_cnt_lsb,
                            (uint32_t)poc->PicOrderCntVal, (uint32_t)poc->prevPicOrderCntVal, (uint32_t)poc->DocOffset,
                            &picture, &reference, &doc, &invalid))
        return AVERROR_BUG;
    poc->PicOrderCntVal = (int32_t)picture;
    poc->prevPicOrderCntVal = (int32_t)reference;
    poc->DocOffset = (int32_t)doc;
    return invalid ? AVERROR_INVALIDDATA : 0;
}
