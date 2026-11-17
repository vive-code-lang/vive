/* Test-only observer in a private relink of the registered decoder. */
#include "vive_h264_entropy.h"
#include "events.h"

bool vive_observed_block(const uint8_t *, size_t, const uint8_t *, size_t,
                         const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t *, uint64_t *);

bool vive_h264_registered_coefficients(const uint8_t *src, size_t bytes, const uint8_t *scan, size_t count,
                                       const uint8_t *quant, size_t qbytes, uint8_t *dst, size_t span,
                                       uint8_t *levels, size_t scratch, uint64_t job, uint64_t start,
                                       uint64_t origin, uint64_t maximum, uint64_t left, uint64_t top,
                                       uint64_t wide, uint64_t big, uint64_t *end, uint64_t *diagnostic)
{
    static int calls;
    const char *denial = getenv("VIVE_CAVLC_DENY_AT");
    if (denial && ++calls == atoi(denial)) {
        fprintf(stderr, "injected CAVLC refusal at call %d\n", calls);
        return false;
    }
    if (!vive_observed_block(src, bytes, scan, count, quant, qbytes, dst, span, levels, scratch,
                             job, start, origin, maximum, left, top, wide, big, end, diagnostic))
        return false;
    if (!*diagnostic && getenv("VIVE_CAVLC_EVENTS")) {
        /* Decode into a second, identity-scanned destination to observe signed levels
         * before the caller's quantization. The real destination was filled above. */
        static const uint8_t natural[16] = { 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15 };
        int32_t raw[16] = { 0 };
        uint64_t raw_end, refusal;
        if (!vive_observed_block(src, bytes, natural, sizeof(natural), NULL, 0, (uint8_t *)raw,
                                 sizeof(raw), levels, scratch, job, start, 0, maximum, left, top,
                                 1, big, &raw_end, &refusal) || refusal || raw_end != *end) abort();
        int total = 0;
        for (int i = 0; i < 16; i++) total += raw[i] != 0;
        int sum = left + top;
        int nc = maximum == 4 ? -1 : maximum == 8 ? -2 : (sum < 64 ? (sum+1)/2 : sum) & 31;
        entropy_event(start, *end, nc, maximum, total, raw);
    }
    return true;
}
