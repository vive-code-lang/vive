#pragma once
#include "lifecycle.hpp"
#include <dlfcn.h>

namespace queue_bench {
// Each independently linked arm owns the timestamps set by its collection operation.
template<std::size_t N, std::size_t Count>
bench::Sample exercise_region(void *symbol, const bench::Settings &settings, const History<N> (&histories)[Count]) {
    Dl_info info{};
    bench::require(dladdr(symbol, &info) != 0, "cannot locate operation clock");
    void *library = dlopen(info.dli_fname, RTLD_NOW | RTLD_LOCAL);
    bench::require(library != nullptr, "cannot open operation clock");
    auto elapsed = reinterpret_cast<Word (*)()>(dlsym(library, "queue_clock_ns"));
    if (!elapsed) elapsed = reinterpret_cast<Word (*)()>(dlsym(library, "queue_rust_clock_ns"));
    bench::require(elapsed != nullptr, "missing operation clock");
    for (const auto &history : histories) {
        if (history.shape != settings.shape) continue;
        bench::require(invoke(symbol, history) == history.digest, "wrong collection history digest");
        bench::Sample sample{0, 0};
        for (Word i = 0; i < std::min<Word>(64, settings.calls); ++i) sample.checksum += invoke(symbol, history);
        for (Word i = 0; i < settings.calls; ++i) {
            sample.checksum += invoke(symbol, history);
            sample.nanoseconds += elapsed();
        }
        dlclose(library);
        return sample;
    }
    throw std::runtime_error("unknown collection region");
}
} // namespace queue_bench
