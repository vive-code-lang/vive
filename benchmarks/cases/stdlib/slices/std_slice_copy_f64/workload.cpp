#include "copy.hpp"

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::copy(symbol, settings, false);
}
