#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"ordered-hit-heavy", {
        {{0, 0}, 0ULL},
        {{1, 0}, 1179ULL},
        {{16, 0}, 17546968541775312356ULL},
        {{128, 0}, 6856958937047718688ULL},
    }},
    {"permuted-hit-heavy", {
        {{0, 1}, 0ULL},
        {{1, 1}, 1179ULL},
        {{16, 1}, 8930044166678340868ULL},
        {{128, 1}, 7857234121508344864ULL},
    }},
    {"ordered-miss-heavy", {
        {{0, 2}, 0ULL},
        {{1, 2}, 1179ULL},
        {{16, 2}, 1996130977304236652ULL},
        {{128, 2}, 8000866093430921056ULL},
    }},
    {"permuted-miss-heavy", {
        {{0, 3}, 0ULL},
        {{1, 3}, 1179ULL},
        {{16, 3}, 13053026788347695980ULL},
        {{128, 3}, 6918172829396754272ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
