// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "views.hpp"

extern "C" bool cpp_format_nintendo_packet_size(std::uint64_t width, std::uint64_t channels,
                                                std::uint64_t *total, std::uint64_t *audio,
                                                std::uint64_t *tables, std::uint64_t *histories) {
    using namespace format;
    if (!admit(out(total), out(audio), out(tables), out(histories)) ||
        channels == 0 || channels > 256 || width > 2147483611) return false;
    const auto bytes = 8 + channels * (width + 36);
    if (bytes > INT32_MAX) return false;
    *total = bytes;
    *audio = width * channels;
    *tables = 32 * channels;
    *histories = 4 * channels;
    return true;
}
