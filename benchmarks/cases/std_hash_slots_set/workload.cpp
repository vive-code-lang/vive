#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<4> histories[] = {
    {"checked-dense-0-pass", {
        {{0, 0, 0, 0}, 7ULL},
        {{7, 0, 0, 0}, 7ULL},
        {{64, 0, 0, 0}, 7ULL},
        {{256, 0, 0, 0}, 7ULL},
    }},
    {"checked-dense-1-pass", {
        {{0, 0, 1, 0}, 7ULL},
        {{7, 0, 1, 0}, 55743151772ULL},
        {{64, 0, 1, 0}, 5351342503175ULL},
        {{256, 0, 1, 0}, 86640783299591ULL},
    }},
    {"checked-dense-16-pass", {
        {{0, 0, 16, 0}, 7ULL},
        {{7, 0, 16, 0}, 891890428247ULL},
        {{64, 0, 16, 0}, 85621480050695ULL},
        {{256, 0, 16, 0}, 1386252532793351ULL},
    }},
    {"raw-dense-1-pass", {
        {{0, 0, 1, 1}, 7ULL},
        {{7, 0, 1, 1}, 55743151772ULL},
        {{64, 0, 1, 1}, 5351342503175ULL},
        {{256, 0, 1, 1}, 86640783299591ULL},
    }},
    {"raw-dense-16-pass", {
        {{0, 0, 16, 1}, 7ULL},
        {{7, 0, 16, 1}, 891890428247ULL},
        {{64, 0, 16, 1}, 85621480050695ULL},
        {{256, 0, 16, 1}, 1386252532793351ULL},
    }},
    {"checked-sparse-0-pass", {
        {{0, 1, 0, 0}, 7ULL},
        {{7, 1, 0, 0}, 7ULL},
        {{64, 1, 0, 0}, 7ULL},
        {{256, 1, 0, 0}, 7ULL},
    }},
    {"checked-sparse-1-pass", {
        {{0, 1, 1, 0}, 7ULL},
        {{7, 1, 1, 0}, 10617743270ULL},
        {{64, 1, 1, 0}, 1274129167151ULL},
        {{256, 1, 1, 0}, 21405369985703ULL},
    }},
    {"checked-sparse-16-pass", {
        {{0, 1, 16, 0}, 7ULL},
        {{7, 1, 16, 0}, 169883892215ULL},
        {{64, 1, 16, 0}, 20386066674311ULL},
        {{256, 1, 16, 0}, 342485919771143ULL},
    }},
    {"raw-sparse-1-pass", {
        {{0, 1, 1, 1}, 7ULL},
        {{7, 1, 1, 1}, 10617743270ULL},
        {{64, 1, 1, 1}, 1274129167151ULL},
        {{256, 1, 1, 1}, 21405369985703ULL},
    }},
    {"raw-sparse-16-pass", {
        {{0, 1, 16, 1}, 7ULL},
        {{7, 1, 16, 1}, 169883892215ULL},
        {{64, 1, 16, 1}, 20386066674311ULL},
        {{256, 1, 16, 1}, 342485919771143ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
