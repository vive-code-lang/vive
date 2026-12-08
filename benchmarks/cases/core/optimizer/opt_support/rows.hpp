// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <array>
#include <cstdint>
#include <memory>
#include <span>
#include <vector>

namespace bench {
// Separate processes allocate at different offsets. Match row spacing and
// cache-line offsets across providers, then vary both inputs and outputs by seed.
template<size_t N>
auto rows(std::vector<uint8_t> &storage, uint64_t seed, std::array<size_t,N> sizes, size_t step = 16) {
    constexpr size_t alignment = 128;
    size_t bytes = 2 * N * alignment;
    for (auto size : sizes) bytes += size;
    storage.assign(bytes, 173);
    std::array<std::span<uint8_t>,N> result;
    auto next = storage.data();
    for (size_t i = 0; i < N; ++i) {
        void *start = next;
        size_t space = storage.data() + bytes - next;
        auto base = static_cast<uint8_t *>(std::align(alignment, sizes[i], start, space));
        auto row = base + step * (seed % (alignment / step));
        seed /= alignment / step;
        result[i] = {row, sizes[i]};
        next = row + sizes[i];
    }
    return result;
}
}
