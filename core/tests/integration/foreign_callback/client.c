#include "vive_drop_fields.abi.h"
#include "vive_round_pair.abi.h"
#include "vive_round_pair.providers.h"
#include <fenv.h>
#include "vive_score_weights.abi.h"
#include "vive_score_weights.providers.h"
#include "vive_score.abi.h"
#include "vive_score.providers.h"
#include "vive_cancel.abi.h"
#include "vive_weighted.abi.h"
#include "vive_weighted.providers.h"
#include "vive_distance.abi.h"
#include "vive_distance.providers.h"
#include "vive_high_bits.abi.h"
#include <assert.h>

// Each borrowed window lies in the original input and expires on return.
bool visit_lines(bool (*line)(void *, const uint8_t *, size_t, uint64_t *),
                 void *ctx, const uint8_t *data, size_t len, uint64_t *total) {
    *total = 0;
    for (size_t start = 0, end = 0; end < len; ++end) {
        if (data[end] != '\n' && end + 1 != len) continue;
        size_t count = end - start + (data[end] != '\n');
        uint64_t weight = UINT64_MAX;
        if (!line(ctx, data + start, count, &weight)) {
            assert(weight == UINT64_MAX);
            return false;
        }
        *total += weight;
        start = end + 1;
    }
    return true;
}

bool call_weigh(bool (*visit)(void *, const vv_obj_Row *, const uint64_t *, size_t, uint64_t *),
                void *ctx, uint64_t *result) {
    vv_obj_Row row = {.field_key = 7, .field_grade = -2};
    uint64_t weights[] = { 3, 1 };
    return visit(ctx, &row, weights, 2, result);
}

bool visit_row(bool (*visit)(void *, uint64_t, uint64_t *), void *ctx, uint64_t *result) {
    return visit(ctx, 1, result);
}

bool visit_upward(bool (*round)(void *, uint8_t *, size_t, uint64_t),
                  void *ctx, uint8_t *dst, size_t len, uint64_t stop) {
    assert(fesetround(FE_UPWARD) == 0);
    bool ok = round(ctx, dst, len, stop);
    assert(fegetround() == FE_UPWARD);
    if (stop == 2) {
        assert(!round(ctx, dst, len, 0));
        return true;
    }
    return ok;
}

static void rounding(void) {
    for (unsigned stop = 0; stop != 3; ++stop) {
        uint8_t bytes[] = {0,0,0x80,0x3f, 0,0,0x80,0x3f};
        assert(feclearexcept(FE_ALL_EXCEPT) == 0);
        assert(feraiseexcept(FE_DIVBYZERO) == 0);
        assert(vive_round_pair(bytes, sizeof bytes, stop) == (stop == 0));
        assert(bytes[0] == 1 && bytes[4] == 0);
        assert(fegetround() == FE_TONEAREST);
        assert(fetestexcept(FE_ALL_EXCEPT) == (FE_DIVBYZERO | FE_INEXACT));
    }
}

static unsigned drops;

void observe_drop(uint64_t id) {
    // Token 5 follows Choice. Token 6 has its own inner registration.
    // Token 7 remains live across a jump while an earlier owner is open.
    bool fresh = !drops || id == 5 || drops == 6 || drops == 7;
    assert(fegetround() == (fresh ? FE_TONEAREST : FE_UPWARD));
    assert(!fesetround(FE_UPWARD));
    drops = drops * 10 + id;
}

int main(void) {
    const unsigned order[] = {21, 21, 21, 24, 12, 235, 61, 721, 62};
    for (unsigned route = 0; route < sizeof order / sizeof *order; route++) {
        uint64_t out = 73;
        drops = 0;
        assert(!vive_drop_fields(0, route, &out));
        assert(out == 73 && drops == order[route] && fegetround() == FE_TONEAREST);
    }
    rounding();
    const uint8_t data[] = "a\nbb\nccc";
    uint64_t result = 99;
    assert(!vive_cancel(data, 8, &result) && result == 99);
    assert(!vive_score(data, 8, 2, &result) && result == 99);
    assert(vive_score(data, 8, 3, &result) && result == 17);
    assert(vive_score(data, 0, 0, &result) && result == 0);
    uint8_t tally[4] = {1};
    const uint8_t weights[12] = {[0] = 2, [4] = 4, [8] = 8};
    assert(vive_score_weights(tally, 4, weights, 12, data, 8, &result) && result == 25);
    assert(tally[0] == 15);
    assert(!vive_score_weights(tally, 4, weights, 8, data, 8, &result) && result == 25);
    assert(tally[0] == 21);
    assert(vive_weighted(21, &result) && result == 42);
    assert(vive_distance(21, &result) && result == 1);
    const uint8_t bytes[] = {7, 0, 0, 0, 0, 0, 0, 128};
    assert(vive_high_bits(bytes, 8, &result) && result == (UINT64_C(1) << 63));
    assert(!vive_high_bits(data, 8, &result) && result == (UINT64_C(1) << 63));
}
