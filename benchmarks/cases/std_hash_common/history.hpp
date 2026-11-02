#pragma once
#include "bench.hpp"
#include <array>
#include <initializer_list>
#include <utility>

namespace hash_bench {
using Word = std::uint64_t;

template<std::size_t N> struct Observation {
    std::array<Word, N> arguments;
    Word expected;
    bool accepted = true;
};

template<std::size_t N> struct Scenario {
    std::string_view name;
    // The final observation is the measured history. Earlier rows exercise edges.
    std::initializer_list<Observation<N>> observations;
};

template<std::size_t N, class Measure, std::size_t... I>
bench::Sample exercise(void *symbol, const bench::Settings &settings,
                       const Scenario<N> &scenario, Measure measure, std::index_sequence<I...>) {
    using Kernel = bool (*)(decltype((void)I, Word{})..., Word *);
    auto kernel = reinterpret_cast<Kernel>(symbol);
    constexpr Word untouched = 0x9e3779b97f4a7c15ULL;
    for (const auto &row : scenario.observations) {
        Word observed = untouched;
        auto accepted = kernel(row.arguments[I]..., &observed);
        const Word expected = row.accepted ? row.expected : untouched;
        if (accepted != row.accepted || observed != expected) {
            std::string detail = std::string(scenario.name) + " arguments";
            for (Word argument : row.arguments) detail += " " + std::to_string(argument);
            detail += accepted ? " accepted " : " refused ";
            detail += std::to_string(observed) + ", expected ";
            detail += row.accepted ? "accept " : "refuse ";
            throw std::runtime_error(detail + std::to_string(expected));
        }
    }
    const auto &row = *(scenario.observations.end() - 1);
    return measure(settings, [&](Word) {
        Word observed = untouched;
        bench::require(kernel(row.arguments[I]..., &observed), "measured collection history refused");
        return observed;
    });
}

template<std::size_t N, std::size_t M, class Measure>
bench::Sample exercise(void *symbol, const bench::Settings &settings,
                       const Scenario<N> (&scenarios)[M], Measure measure) {
    for (const auto &scenario : scenarios)
        if (scenario.name == settings.shape)
            return exercise(symbol, settings, scenario, measure, std::make_index_sequence<N>{});
    throw std::invalid_argument("unknown collection history");
}
template<std::size_t N, std::size_t M>
bench::Sample exercise(void *symbol, const bench::Settings &settings,
                       const Scenario<N> (&scenarios)[M]) {
    return exercise(symbol, settings, scenarios, [](const auto &s, auto operation) {
        return bench::measure(s, operation);
    });
}
} // namespace hash_bench
