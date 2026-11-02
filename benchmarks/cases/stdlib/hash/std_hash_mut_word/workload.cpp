#include "map_mut.hpp"

static const map_mut::Case histories[] = {
    {"keys-values-dense-inspect", 0, 0, false, false},
    {"keys-values-dense-edit", 0, 1, false, false},
    {"keys-values-dense-replace", 0, 2, false, false},
    {"keys-values-dense-first-16", 0, 1, false, true},
    {"keys-values-sparse-inspect", 0, 0, true, false},
    {"keys-values-sparse-edit", 0, 1, true, false},
    {"keys-values-sparse-replace", 0, 2, true, false},
    {"keys-values-sparse-first-16", 0, 1, true, true},
    {"values-dense-inspect", 1, 0, false, false},
    {"values-dense-edit", 1, 1, false, false},
    {"values-dense-replace", 1, 2, false, false},
    {"values-dense-first-16", 1, 1, false, true},
    {"values-sparse-inspect", 1, 0, true, false},
    {"values-sparse-edit", 1, 1, true, false},
    {"values-sparse-replace", 1, 2, true, false},
    {"values-sparse-first-16", 1, 1, true, true},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return map_mut::exercise(symbol, settings, histories);
}
