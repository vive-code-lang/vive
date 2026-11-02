#pragma once
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>

namespace bench {
struct Settings {
    std::string_view shape;
    std::uint64_t calls;
    std::uint64_t seed;
};
struct Sample {
    std::uint64_t nanoseconds;
    std::uint64_t checksum;
};

inline void require(bool condition, const char *message) {
    if (!condition) throw std::runtime_error(message);
}

// Callers construct the input corpus and verify its complete outputs before timing.
// An opaque kernel call crosses the same native ABI in all implementations.
template<class Operation>
Sample measure(const Settings &settings, Operation operation) {
    if (settings.calls == 0) return {0, 0};
    std::uint64_t checksum = 0;
    for (std::uint64_t i = 0; i < std::min<std::uint64_t>(settings.calls, 64); ++i)
        checksum += operation(i);
    const auto start = std::chrono::steady_clock::now();
    for (std::uint64_t i = 0; i < settings.calls; ++i) checksum += operation(i);
    const auto elapsed = std::chrono::steady_clock::now() - start;
    return {static_cast<std::uint64_t>(std::chrono::duration_cast<std::chrono::nanoseconds>(elapsed).count()), checksum};
}

Sample exercise(void *symbol, const Settings &settings);
} // namespace bench
