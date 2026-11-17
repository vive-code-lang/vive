/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include "libavcodec/golomb.h"
#include "libavcodec/evc_parse.h"
#include "libavutil/mem.h"

static int checked_poc(const EVCParamSets *, const EVCParserSliceHeader *, EVCParserPoc *,
                       enum EVCNALUnitType, int);
static int checked_slice(GetBitContext *, EVCParserSliceHeader *, const EVCParamSets *, enum EVCNALUnitType);

#define ff_evc_derive_poc checked_poc
#define ff_evc_parse_slice_header checked_slice
#include <evc_slice_adapter.h>
#undef ff_evc_derive_poc
#undef ff_evc_parse_slice_header

static EVCParamSets sets;
static EVCParserPPS pps;
static EVCParserSPS sps;
static unsigned long pocs, headers, errors;

static int compare_poc(EVCParserSliceHeader *sh, EVCParserPoc start, int idr, int tid)
{
    EVCParserPoc a = start, b = start;
    int x = ff_evc_derive_poc(&sets, sh, &a, idr, tid);
    int y = checked_poc(&sets, sh, &b, idr, tid);
    if (x != y || memcmp(&a, &b, sizeof(a))) {
        fprintf(stderr, "POC %lu: mode %u, bits %u, group %u, tid %d, idr %d, lsb %u, input %d/%d/%d: "
                "stock %d %d/%d/%d, Surface %d %d/%d/%d\n",
                pocs, sps.sps_pocs_flag, sps.log2_max_pic_order_cnt_lsb_minus4 + 4,
                sps.log2_sub_gop_length, tid, idr, sh->slice_pic_order_cnt_lsb, start.PicOrderCntVal,
                start.prevPicOrderCntVal, start.DocOffset, x, a.PicOrderCntVal, a.prevPicOrderCntVal, a.DocOffset,
                y, b.PicOrderCntVal, b.prevPicOrderCntVal, b.DocOffset);
        return 1;
    }
    pocs++;
    return 0;
}

static int picture_orders(void)
{
    const int bases[] = { -100000, 0, 65000 };
    EVCParserSliceHeader sh = { 0 };
    EVCParserPoc initial = { 35, 27, -1 };
    if (compare_poc(&sh, initial, 0, 2))
        return 1;
    sets.pps[0] = &pps;
    if (compare_poc(&sh, initial, 0, 2))
        return 1;
    sets.sps[0] = &sps;
    for (int lg = 0; lg <= 5; lg++) {
        sps.log2_sub_gop_length = lg;
        for (int d = -1; d < (1 << lg); d++)
            for (int tid = 0; tid <= 7; tid++)
                for (int idr = 0; idr <= 1; idr++)
                    for (int j = 0; j < FF_ARRAY_ELEMS(bases); j++) {
                        EVCParserPoc start = { bases[j] - 3, bases[j], d };
                        if (compare_poc(&sh, start, idr, tid))
                            return 1;
                    }
    }
    sps.sps_pocs_flag = 1;
    for (int bits = 4; bits <= 16; bits++) {
        int span = 1 << bits;
        int points[] = { 0, 1, span / 2 - 1, span / 2, span / 2 + 1, span - 2, span - 1 };
        sps.log2_max_pic_order_cnt_lsb_minus4 = bits - 4;
        for (int hi = -2; hi <= 2; hi++)
            for (int a = 0; a < FF_ARRAY_ELEMS(points); a++)
                for (int b = 0; b < FF_ARRAY_ELEMS(points); b++)
                    for (int idr = 0; idr <= 1; idr++) {
                        EVCParserPoc start = { hi * span + points[a], -73, 3 };
                        sh.slice_pic_order_cnt_lsb = points[b];
                        if (compare_poc(&sh, start, idr, 3))
                            return 1;
                    }
    }
    return 0;
}

static int slice(const uint8_t *cfg, const uint8_t *data)
{
    EVCParserSliceHeader a, b;
    GetBitContext ga, gb;
    int x, y;
    memset(&a, 0xa5, sizeof(a));
    memset(&b, 0xa5, sizeof(b));
    memset(&sets, 0, sizeof(sets));
    if (cfg[5] != 1)
        sets.pps[cfg[6]] = &pps;
    if (cfg[5] != 2)
        sets.sps[pps.pps_seq_parameter_set_id] = &sps;
    pps.single_tile_in_pic_flag = cfg[7];
    pps.arbitrary_slice_present_flag = cfg[8];
    pps.tile_id_len_minus1 = cfg[9] - 1;
    sps.sps_mmvd_flag = cfg[10];
    sps.sps_alf_flag = cfg[11];
    sps.chroma_format_idc = cfg[12];
    sps.sps_pocs_flag = !!cfg[13];
    sps.log2_max_pic_order_cnt_lsb_minus4 = cfg[13] ? cfg[13] - 4 : 0;
    if (init_get_bits(&ga, data, AV_RB16(cfg + 2)) < 0)
        return 2;
    skip_bits_long(&ga, cfg[4]);
    gb = ga;
    x = ff_evc_parse_slice_header(&ga, &a, &sets, cfg[14]);
    y = checked_slice(&gb, &b, &sets, cfg[14]);
    if (x != y || get_bits_count(&ga) != get_bits_count(&gb) || memcmp(&a, &b, sizeof(a))) {
        fprintf(stderr, "slice %lu: rc %d/%d, bit %d/%d, id %u/%u\n", headers, x, y,
                get_bits_count(&ga), get_bits_count(&gb), a.slice_pic_parameter_set_id, b.slice_pic_parameter_set_id);
        for (int i = 0; i < sizeof(a); i++)
            if (((uint8_t *)&a)[i] != ((uint8_t *)&b)[i]) {
                fprintf(stderr, "first differing header byte %d: %u/%u\n", i, ((uint8_t *)&a)[i], ((uint8_t *)&b)[i]);
                break;
            }
        return 1;
    }
    headers++;
    errors += x != 0;
    return 0;
}

int main(void)
{
    uint8_t cfg[15];
    if (picture_orders())
        return 1;
    while (fread(cfg, 1, sizeof(cfg), stdin) == sizeof(cfg)) {
        unsigned size = AV_RB16(cfg);
        uint8_t *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!data || fread(data, 1, size, stdin) != size)
            return 2;
        int rc = slice(cfg, data);
        av_free(data);
        if (rc)
            return rc;
    }
    printf("%lu POC transitions; %lu slice headers (%lu invalid) matched including cursor and all fields\n",
           pocs, headers, errors);
    return ferror(stdin) || ferror(stdout);
}
