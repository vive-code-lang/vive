/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included only by the prediction differential's two instrumented decoders. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Fault at a syntax-service boundary after the real arithmetic state changes.
 * The stock and Surface schedulers must agree on prior writes and whether
 * the next motion component is consumed before the refusal propagates. */
static int avc_probe_reject(const char *kind, unsigned *counter)
{
    const char *fault = getenv("VIVE_AVC_PREDICTION_FAULT");
    if (!fault || strncmp(fault, kind, strlen(kind)))
        return 0;
    return ++*counter == (unsigned)strtoul(fault + strlen(kind), NULL, 10);
}

static int avc_probe_ref(H264SliceContext *sl, int list, int index)
{
    static unsigned counter;
    int ref = decode_cabac_mb_ref(sl, list, index);
    return avc_probe_reject("ref:", &counter) ? INT_MAX : ref;
}

static int avc_probe_mvd(H264SliceContext *sl, int base, int sum, int *absolute)
{
    static unsigned counter;
    int value = decode_cabac_mb_mvd(sl, base, sum, absolute);
    return avc_probe_reject("mvd:", &counter) ? INT_MIN : value;
}

#define decode_cabac_mb_ref avc_probe_ref
#define decode_cabac_mb_mvd avc_probe_mvd

static void avc_trace_prediction(const H264Context *h, const H264SliceContext *sl,
                                 int before, int after, int parts, int transform, int status)
{
    static FILE *file;
    if (!file)
        file = fopen(getenv("VIVE_AVC_PREDICTION_TRACE"), "wb");
    if (!file)
        abort();
    const int32_t fields[] = {
        status, before, after, parts, transform, sl->mb_xy, sl->mb_x, sl->mb_y,
        h->poc.frame_num, sl->cabac.low, sl->cabac.range,
        (int)(sl->cabac.bytestream - sl->cabac.bytestream_start),
        sl->chroma_pred_mode, sl->intra16x16_pred_mode, h->chroma_pred_mode_table[sl->mb_xy]
    };
    const uint32_t bytes = sizeof(fields) + sizeof(sl->sub_mb_type) + sizeof(sl->cabac_state)
                         + sizeof(sl->intra4x4_pred_mode_cache) + sizeof(sl->ref_cache)
                         + sizeof(sl->mv_cache) + sizeof(sl->mvd_cache) + sizeof(sl->direct_cache);
    fwrite(&bytes, sizeof(bytes), 1, file);
    fwrite(fields, sizeof(fields), 1, file);
    fwrite(sl->sub_mb_type, sizeof(sl->sub_mb_type), 1, file);
    fwrite(sl->cabac_state, sizeof(sl->cabac_state), 1, file);
    fwrite(sl->intra4x4_pred_mode_cache, sizeof(sl->intra4x4_pred_mode_cache), 1, file);
    fwrite(sl->ref_cache, sizeof(sl->ref_cache), 1, file);
    fwrite(sl->mv_cache, sizeof(sl->mv_cache), 1, file);
    fwrite(sl->mvd_cache, sizeof(sl->mvd_cache), 1, file);
    fwrite(sl->direct_cache, sizeof(sl->direct_cache), 1, file);
    if (ferror(file))
        abort();
}
