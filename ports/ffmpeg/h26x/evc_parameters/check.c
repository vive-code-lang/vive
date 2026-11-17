/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include "libavcodec/evc_ps.c"
#include "libavutil/intreadwrite.h"

/* Dispatch to the generated readers using the same FFmpeg layout as stock. */
static int checked_sps(GetBitContext *, EVCParamSets *);
static int checked_pps(GetBitContext *, EVCParamSets *);
static void checked_free(EVCParamSets *);
#define ff_evc_parse_sps checked_sps
#define ff_evc_parse_pps checked_pps
#define ff_evc_ps_free checked_free
#include <evc_parameters_adapter.h>
#undef ff_evc_parse_sps
#undef ff_evc_parse_pps
#undef ff_evc_ps_free

static int compare_slots(const EVCParamSets *a, const EVCParamSets *b)
{
    for (unsigned kind = 0; kind <= 1; kind++) {
        unsigned count = kind ? EVC_MAX_PPS_COUNT : EVC_MAX_SPS_COUNT;
        size_t bytes = kind ? sizeof(EVCParserPPS) : sizeof(EVCParserSPS);
        for (unsigned i = 0; i < count; i++) {
            const uint8_t *left = kind ? (void *)a->pps[i] : (void *)a->sps[i];
            const uint8_t *right = kind ? (void *)b->pps[i] : (void *)b->sps[i];
            if (!left && !right)
                continue;
            if (!left || !right || memcmp(left, right, bytes)) {
                fprintf(stderr, "%s slot %u differs", kind ? "PPS" : "SPS", i);
                if (left && right)
                    for (size_t j = 0; j < bytes; j++)
                        if (left[j] != right[j]) {
                            fprintf(stderr, " at byte %zu: %u/%u", j, left[j], right[j]);
                            break;
                        }
                fputc('\n', stderr);
                return 1;
            }
        }
    }
    return 0;
}

int main(void)
{
    EVCParamSets stock = { 0 }, checked = { 0 };
    uint8_t head[11];
    unsigned cases = 0, ok = 0, invalid = 0, oom = 0, resets = 0;
    while (fread(head, 1, sizeof(head), stdin) == sizeof(head)) {
        unsigned bytes = AV_RB32(head), end = AV_RB32(head + 4);
        int pps = head[8] & 1, reset = head[8] & 2;
        uint8_t *src = av_mallocz(bytes + AV_INPUT_BUFFER_PADDING_SIZE);
        GetBitContext a, b;
        if (!src || fread(src, 1, bytes, stdin) != bytes || init_get_bits(&a, src, end) < 0)
            return 2;
        skip_bits_long(&a, head[9]);
        b = a;
        if (reset) {
            ff_evc_ps_free(&stock);
            checked_free(&checked);
            resets++;
            if (compare_slots(&stock, &checked))
                return 1;
        }
        EVCParamSets old_stock = stock, old_checked = checked;
        if (head[10]) av_max_alloc(1);
        int ra = pps ? ff_evc_parse_pps(&a, &stock) : ff_evc_parse_sps(&a, &stock);
        int rb = pps ? checked_pps(&b, &checked) : checked_sps(&b, &checked);
        av_max_alloc(INT_MAX);
        int same_lifetime = 1;
        for (unsigned i = 0; i < EVC_MAX_SPS_COUNT; i++)
            same_lifetime &= (old_stock.sps[i] == stock.sps[i]) == (old_checked.sps[i] == checked.sps[i]);
        for (unsigned i = 0; i < EVC_MAX_PPS_COUNT; i++)
            same_lifetime &= (old_stock.pps[i] == stock.pps[i]) == (old_checked.pps[i] == checked.pps[i]);
        if (ra != rb || !same_lifetime || get_bits_count(&a) != get_bits_count(&b) || compare_slots(&stock, &checked)) {
            fprintf(stderr, "case %u, %s, %u bytes, %u bits, start %u, status %d/%d, final bits %d/%d\n",
                    cases, pps ? "PPS" : "SPS", bytes, end, head[9], ra, rb, get_bits_count(&a), get_bits_count(&b));
            return 1;
        }
        if (ra == 0) ok++;
        else if (ra == AVERROR_INVALIDDATA) invalid++;
        else if (ra == AVERROR(ENOMEM)) oom++;
        else return 2;
        cases++;
        av_free(src);
    }
    ff_evc_ps_free(&stock);
    checked_free(&checked);
    printf("%u parameter reads matched, %u success, %u invalid, %u allocation refusals, %u resets\n",
           cases, ok, invalid, oom, resets);
    return compare_slots(&stock, &checked);
}
