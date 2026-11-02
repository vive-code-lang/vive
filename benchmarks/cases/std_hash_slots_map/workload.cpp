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
        {{7, 0, 1, 0}, 1895267159410ULL},
        {{64, 0, 1, 0}, 181945645041063ULL},
        {{256, 0, 1, 0}, 2945786631108743ULL},
    }},
    {"checked-dense-16-pass", {
        {{0, 0, 16, 0}, 7ULL},
        {{7, 0, 16, 0}, 30324274550455ULL},
        {{64, 0, 16, 0}, 2911130320656903ULL},
        {{256, 0, 16, 0}, 47132586097739783ULL},
    }},
    {"raw-dense-1-pass", {
        {{0, 0, 1, 1}, 7ULL},
        {{7, 0, 1, 1}, 1895267159410ULL},
        {{64, 0, 1, 1}, 181945645041063ULL},
        {{256, 0, 1, 1}, 2945786631108743ULL},
    }},
    {"raw-dense-16-pass", {
        {{0, 0, 16, 1}, 7ULL},
        {{7, 0, 16, 1}, 30324274550455ULL},
        {{64, 0, 16, 1}, 2911130320656903ULL},
        {{256, 0, 16, 1}, 47132586097739783ULL},
    }},
    {"checked-sparse-0-pass", {
        {{0, 1, 0, 0}, 7ULL},
        {{7, 1, 0, 0}, 7ULL},
        {{64, 1, 0, 0}, 7ULL},
        {{256, 1, 0, 0}, 7ULL},
    }},
    {"checked-sparse-1-pass", {
        {{0, 1, 1, 0}, 7ULL},
        {{7, 1, 1, 0}, 361003270920ULL},
        {{64, 1, 1, 0}, 43320391678847ULL},
        {{256, 1, 1, 0}, 727782579447271ULL},
    }},
    {"checked-sparse-16-pass", {
        {{0, 1, 16, 0}, 7ULL},
        {{7, 1, 16, 0}, 5776052334615ULL},
        {{64, 1, 16, 0}, 693126266861447ULL},
        {{256, 1, 16, 0}, 11644521271156231ULL},
    }},
    {"raw-sparse-1-pass", {
        {{0, 1, 1, 1}, 7ULL},
        {{7, 1, 1, 1}, 361003270920ULL},
        {{64, 1, 1, 1}, 43320391678847ULL},
        {{256, 1, 1, 1}, 727782579447271ULL},
    }},
    {"raw-sparse-16-pass", {
        {{0, 1, 16, 1}, 7ULL},
        {{7, 1, 16, 1}, 5776052334615ULL},
        {{64, 1, 16, 1}, 693126266861447ULL},
        {{256, 1, 16, 1}, 11644521271156231ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
