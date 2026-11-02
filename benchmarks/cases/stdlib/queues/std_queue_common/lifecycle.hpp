#pragma once
#include "bench.hpp"
#include <array>
#include <tuple>

namespace queue_bench {
using Word = std::uint64_t;

template<std::size_t N>
struct History {
    std::string_view shape;
    std::array<Word, N> arguments;
    Word digest;
};

template<std::size_t N> Word invoke(void *symbol, const History<N> &history) {
    Word digest = 0;
    bool ok = std::apply([&](auto... arguments) {
        using Entry = bool (*)(decltype(arguments)..., Word *);
        return reinterpret_cast<Entry>(symbol)(arguments..., &digest);
    }, history.arguments);
    bench::require(ok, "valid collection history refused");
    return digest;
}

template<std::size_t N, std::size_t Count>
bench::Sample exercise(void *symbol, const bench::Settings &settings, const History<N> (&histories)[Count]) {
    for (const auto &history : histories) {
        if (history.shape != settings.shape) continue;
        bench::require(invoke(symbol, history) == history.digest, "wrong collection history digest");
        return bench::measure(settings, [&](Word) { return invoke(symbol, history); });
    }
    throw std::runtime_error("unknown collection history");
}
} // namespace queue_bench
