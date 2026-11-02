#pragma once
#include "scalar.hpp"

namespace slice_bench {
template<std::size_t N, std::size_t Count>
bench::Sample resident(void *symbol, const bench::Settings& settings, const Trial<N> (&trials)[Count]) {
    const auto& trial = checked(symbol, settings, trials);
    if (!settings.calls) return {0, 0};
    Trial<N> timer{};
    timer.arguments[0] = UINT64_MAX;
    auto query = [&] {
        Word digest = 0;
        bench::require(invoke(symbol, trial, &digest), "resident query refused");
        return digest;
    };
    for (Word i = 0; i < std::min<Word>(settings.calls, 64); ++i) query();
    Word elapsed = 0, checksum = 0;
    timer.arguments[1] = 1;
    bench::require(invoke(symbol, timer, &elapsed), "could not reset query timer");
    for (Word i = 0; i < settings.calls; ++i) checksum += query();
    timer.arguments[1] = 0;
    bench::require(invoke(symbol, timer, &elapsed), "could not read query timer");
    return {elapsed, checksum};
}
} // namespace slice_bench
