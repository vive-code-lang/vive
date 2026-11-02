// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <array>
#include <cstddef>
#include <cstdint>

struct Range {
    uintptr_t first, last;

    bool overlaps(Range other) const {
        return first <= other.last && other.first <= last;
    }
};

static std::array<uint64_t, 4> header(const uint8_t *input, size_t length) {
    if (length == 0 || (input[0] & 0x82) != 2) return {};
    size_t offset = (input[0] & 4) ? 2 : 1;
    uint64_t payload = 0;
    for (unsigned group = 0; group < 8; ++group) {
        if (offset >= length) return {};
        const uint8_t octet = input[offset++];
        payload |= uint64_t(octet & 0x7f) << (group * 7);
        if (!(octet & 0x80)) break;
    }
    const uint64_t span = offset + payload;
    if (span > INT32_MAX) return {};
    return {1, span, payload, uint64_t((input[0] >> 3) & 15)};
}

extern "C" bool vive_source(const uint8_t *input, size_t length, uint64_t *tag,
                            uint64_t *span, uint64_t *payload, uint64_t *kind) {
    const uintptr_t address = reinterpret_cast<uintptr_t>(input);
    if (length && (!input || length - 1 > UINTPTR_MAX - address)) return false;
    const std::array<uint64_t *, 4> outputs{tag, span, payload, kind};
    std::array<Range, 4> ranges;
    for (size_t i = 0; i < outputs.size(); ++i) {
        const uintptr_t first = reinterpret_cast<uintptr_t>(outputs[i]);
        if (first == 0 || UINTPTR_MAX - first < sizeof(uint64_t) - 1) return false;
        ranges[i] = {first, first + sizeof(uint64_t) - 1};
        if (length && ranges[i].overlaps({address, address + length - 1})) return false;
        for (size_t j = 0; j < i; ++j)
            if (ranges[i].overlaps(ranges[j])) return false;
    }
    auto values = header(input, length);
    for (size_t i = 0; i < outputs.size(); ++i) *outputs[i] = values[i];
    return true;
}
