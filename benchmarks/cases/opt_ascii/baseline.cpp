// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "view.hpp"

extern "C" bool cpp_opt_ascii(std::uint8_t *data, std::size_t length, std::uint64_t stop,
                              std::uint64_t cursor, std::uint64_t *out) {
    if (!opt::admitted(data, length, out)) return false;
    std::uint8_t byte = 231;
    while (cursor < stop) {
        if (cursor >= length) {
            if (length) data[0] = static_cast<std::uint8_t>(cursor);
            return false;
        }
        byte = data[cursor++];
        if (byte >= 128) {
            data[0] = byte;
            break;
        }
    }
    *out = (cursor << 8) ^ byte;
    return true;
}
